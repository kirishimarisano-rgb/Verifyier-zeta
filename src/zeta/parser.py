"""Recursive-descent parser for Zeta (.zeta / .zeta.spec)."""

from __future__ import annotations

from contextlib import contextmanager
from pathlib import Path
from typing import Iterator, Optional

from zeta.ast_nodes import (
    ArrayLit,
    ArrayType,
    AssertStmt,
    AssignStmt,
    BinOp,
    BoolLit,
    CallExpr,
    CastExpr,
    EnumDecl,
    EnumLit,
    Expr,
    ExprStmt,
    FieldExpr,
    FnDecl,
    ForbiddenExpr,
    ForbiddenItem,
    ForbiddenStmt,
    IfExpr,
    IfStmt,
    IndexExpr,
    IntLit,
    Item,
    LetStmt,
    MapLit,
    MapType,
    MatchArm,
    MatchExpr,
    OldExpr,
    Param,
    PrimitiveType,
    Program,
    QuantifierExpr,
    ReturnStmt,
    Span,
    SpecFnDecl,
    Stmt,
    StructDecl,
    StructField,
    StructLit,
    StructType,
    TypeNode,
    UnaryOp,
    VarExpr,
    WhileStmt,
)
from zeta.lexer import LexError, Token, tokenize


class ParseError(Exception):
    def __init__(self, message: str, line: int, col: int) -> None:
        super().__init__(f"Parse error at {line}:{col}: {message}")
        self.message = message
        self.line = line
        self.col = col


# Deterministic structural limits. Every later pass (typechecker, verifier, code generators, and the
# Python and Rust compilers) recurses over this tree, so an unbounded one would crash them instead.
MAX_EXPR_DEPTH = 128
MAX_BLOCK_DEPTH = 64
MAX_ELSE_IF_CHAIN = 256


class Parser:
    def __init__(self, tokens: list[Token], source_path: Optional[str] = None) -> None:
        self.tokens = tokens
        self.pos = 0
        self.source_path = source_path
        self._expr_depth = 0
        self._block_depth = 0

    @contextmanager
    def _nested(self, counter: str, limit: int, what: str) -> Iterator[None]:
        depth = getattr(self, counter) + 1
        if depth > limit:
            tok = self.peek()
            raise ParseError(f"{what} nested deeper than {limit} levels", tok.line, tok.col)
        setattr(self, counter, depth)
        try:
            yield
        finally:
            setattr(self, counter, depth - 1)

    # ------------------------------------------------------------------
    # Token helpers
    # ------------------------------------------------------------------

    def peek(self, offset: int = 0) -> Token:
        idx = self.pos + offset
        if idx >= len(self.tokens):
            return self.tokens[-1]
        return self.tokens[idx]

    def advance(self) -> Token:
        tok = self.tokens[self.pos]
        if self.pos < len(self.tokens) - 1:
            self.pos += 1
        return tok

    def match(self, *kinds: str) -> Optional[Token]:
        if self.peek().kind in kinds:
            return self.advance()
        return None

    def expect(self, kind: str, msg: Optional[str] = None) -> Token:
        tok = self.peek()
        if tok.kind != kind:
            detail = msg or f"expected {kind}, got {tok.kind} ({tok.value!r})"
            raise ParseError(detail, tok.line, tok.col)
        return self.advance()

    def _consume_balanced(self, open_kind: str, close_kind: str) -> None:
        self.expect(open_kind)
        depth = 1
        while depth > 0 and self.peek().kind != "EOF":
            tok = self.advance()
            if tok.kind == open_kind:
                depth += 1
            elif tok.kind == close_kind:
                depth -= 1

    def _consume_forbidden_tail(self, *, consume_semi: bool = True) -> str:
        """Consume optional payload of a forbidden construct so parsing continues cleanly."""
        parts: list[str] = []
        if self.peek().kind == "BANG":
            self.advance()
            parts.append("!")
        if self.peek().kind == "LBRACE":
            self._consume_balanced("LBRACE", "RBRACE")
            parts.append("{...}")
        elif self.peek().kind == "LPAREN":
            self._consume_balanced("LPAREN", "RPAREN")
            parts.append("(...)")
        elif self.peek().kind in ("FN", "SPEC", "STRUCT"):
            # e.g., extern fn foo(...) -> i64; or extern fn foo() { ... }
            while self.peek().kind not in ("SEMI", "LBRACE", "EOF"):
                parts.append(self.advance().value)
            if self.peek().kind == "LBRACE":
                self._consume_balanced("LBRACE", "RBRACE")
                parts.append("{...}")
        if consume_semi and self.peek().kind == "SEMI":
            self.advance()
        return " ".join(parts).strip()

    # ------------------------------------------------------------------
    # Top-level program
    # ------------------------------------------------------------------

    def parse_program(self) -> Program:
        items: list[Item] = []
        while self.peek().kind != "EOF":
            items.append(self.parse_item())
        _check_expression_depth(items)
        return Program(items=items, source_path=self.source_path)

    def parse_item(self) -> Item:
        tok = self.peek()
        if tok.kind == "FORBIDDEN":
            self.advance()
            detail = self._consume_forbidden_tail()
            return ForbiddenItem(keyword=tok.value, detail=detail, span=tok.span)
        if tok.kind == "STRUCT":
            return self.parse_struct_decl()
        if tok.kind == "ENUM":
            return self.parse_enum_decl()
        if tok.kind == "SPEC":
            return self.parse_spec_fn_decl()
        if tok.kind == "FN":
            return self.parse_fn_decl()
        raise ParseError(
            f"Expected top-level declaration (struct, enum, spec fn, fn), got {tok.kind} ({tok.value!r})",
            tok.line,
            tok.col,
        )

    def parse_enum_decl(self) -> EnumDecl:
        kw = self.expect("ENUM")
        if self.peek().kind == "FORBIDDEN":
            ftok = self.advance()
            if self.peek().kind == "LBRACE":
                self._consume_balanced("LBRACE", "RBRACE")
            return ForbiddenItem(keyword=ftok.value, detail="enum name", span=ftok.span)  # type: ignore[return-value]
        name_tok = self.expect("IDENT", "expected enum name")
        self.expect("LBRACE")
        variants: list[str] = []
        while self.peek().kind != "RBRACE":
            if self.peek().kind == "FORBIDDEN":
                v_tok = self.advance()
            else:
                v_tok = self.expect("IDENT", "expected enum variant name")
            variants.append(v_tok.value)
            if not self.match("COMMA"):
                break
        self.expect("RBRACE")
        if not variants:
            raise ParseError(f"Enum '{name_tok.value}' must declare at least one variant", kw.line, kw.col)
        return EnumDecl(name=name_tok.value, variants=variants, span=kw.span)

    def parse_struct_decl(self) -> StructDecl:
        kw = self.expect("STRUCT")
        if self.peek().kind == "FORBIDDEN":
            ftok = self.advance()
            self._consume_balanced("LBRACE", "RBRACE") if self.peek().kind == "LBRACE" else None
            return ForbiddenItem(keyword=ftok.value, detail="struct name", span=ftok.span)  # type: ignore[return-value]
        name_tok = self.expect("IDENT", "expected struct name")
        self.expect("LBRACE")
        fields: list[StructField] = []
        while self.peek().kind != "RBRACE":
            f_tok = self.peek()
            if f_tok.kind == "FORBIDDEN":
                self.advance()
                self.expect("COLON")
                ftype = self.parse_type()
                fields.append(StructField(name=f_tok.value, type_ann=ftype, span=f_tok.span))
            else:
                fname = self.expect("IDENT", "expected field name")
                self.expect("COLON")
                ftype = self.parse_type()
                fields.append(StructField(name=fname.value, type_ann=ftype, span=fname.span))
            if not self.match("COMMA"):
                break
        self.expect("RBRACE")
        return StructDecl(name=name_tok.value, fields=fields, span=kw.span)

    def parse_params(self) -> list[Param]:
        self.expect("LPAREN")
        params: list[Param] = []
        while self.peek().kind != "RPAREN":
            start_tok = self.peek()
            mutable = bool(self.match("MUT"))
            if self.peek().kind == "FORBIDDEN":
                p_tok = self.advance()
            else:
                p_tok = self.expect("IDENT", "expected parameter name")
            self.expect("COLON")
            ptype = self.parse_type()
            params.append(Param(name=p_tok.value, mutable=mutable, type_ann=ptype, span=start_tok.span))
            if not self.match("COMMA"):
                break
        self.expect("RPAREN")
        return params

    def parse_contract_clauses(self) -> tuple[list[Expr], list[Expr]]:
        requires: list[Expr] = []
        ensures: list[Expr] = []
        while self.peek().kind in ("REQUIRES", "ENSURES"):
            kind = self.advance().kind
            clauses = self.parse_expr_clause_block()
            if kind == "REQUIRES":
                requires.extend(clauses)
            else:
                ensures.extend(clauses)
        return requires, ensures

    def parse_expr_clause_block(self) -> list[Expr]:
        self.expect("LBRACE")
        clauses: list[Expr] = []
        while self.peek().kind != "RBRACE":
            clauses.append(self.parse_expr())
            if self.match("SEMI"):
                continue
            if self.peek().kind == "COMMA":
                self.advance()
                continue
            break
        self.expect("RBRACE")
        return clauses

    def parse_spec_fn_decl(self) -> SpecFnDecl:
        kw = self.expect("SPEC")
        self.expect("FN", "expected 'fn' after 'spec'")
        if self.peek().kind == "FORBIDDEN":
            name_tok = self.advance()
        else:
            name_tok = self.expect("IDENT", "expected spec function name")
        params = self.parse_params()
        self.expect("ARROW", "spec fn must declare a return type with '->'")
        ret_type = self.parse_type()
        requires, ensures = self.parse_contract_clauses()
        self.expect("LBRACE")
        if self.match("RETURN"):
            body = self.parse_expr()
            self.match("SEMI")
        else:
            body = self.parse_expr()
            self.match("SEMI")
        self.expect("RBRACE")
        return SpecFnDecl(
            name=name_tok.value,
            params=params,
            return_type=ret_type,
            requires=requires,
            ensures=ensures,
            body=body,
            span=kw.span,
        )

    def parse_fn_decl(self) -> FnDecl:
        kw = self.expect("FN")
        if self.peek().kind == "FORBIDDEN":
            name_tok = self.advance()
        else:
            name_tok = self.expect("IDENT", "expected function name")
        params = self.parse_params()
        if self.match("ARROW"):
            ret_type = self.parse_type()
        else:
            ret_type = PrimitiveType("void", kw.span)
        requires: list[Expr] = []
        ensures: list[Expr] = []
        decreases: Optional[Expr] = None
        while self.peek().kind in ("REQUIRES", "ENSURES", "DECREASES"):
            kind = self.advance().kind
            d_tok = self.peek()
            clauses = self.parse_expr_clause_block()
            if kind == "REQUIRES":
                requires.extend(clauses)
            elif kind == "ENSURES":
                ensures.extend(clauses)
            else:
                if len(clauses) != 1:
                    raise ParseError("fn decreases block must contain exactly one expression", d_tok.line, d_tok.col)
                if decreases is not None:
                    raise ParseError("duplicate decreases clause on fn", d_tok.line, d_tok.col)
                decreases = clauses[0]
        if self.match("SEMI"):
            body: Optional[list[Stmt]] = None
        else:
            body = self.parse_block(allow_tail_return=not (isinstance(ret_type, PrimitiveType) and ret_type.name == "void"))
        return FnDecl(
            name=name_tok.value,
            params=params,
            return_type=ret_type,
            requires=requires,
            ensures=ensures,
            body=body,
            span=kw.span,
            decreases=decreases,
        )

    # ------------------------------------------------------------------
    # Types
    # ------------------------------------------------------------------

    def parse_type(self) -> TypeNode:
        with self._nested("_expr_depth", MAX_EXPR_DEPTH, "Type"):
            return self._parse_type()

    def _parse_type(self) -> TypeNode:
        tok = self.peek()
        if tok.kind == "TYPE_PRIM":
            self.advance()
            return PrimitiveType(tok.value, tok.span)
        if tok.kind == "ARRAY":
            self.advance()
            self.expect("LT", "expected '<' after Array")
            elem = self.parse_type()
            self.expect("GT", "expected '>' closing Array<T>")
            return ArrayType(elem=elem, span=tok.span)
        if tok.kind == "MAP":
            self.advance()
            self.expect("LT", "expected '<' after Map")
            key_t = self.parse_type()
            self.expect("COMMA", "expected ',' between Map key and value types")
            val_t = self.parse_type()
            self.expect("GT", "expected '>' closing Map<K, V>")
            return MapType(key=key_t, val=val_t, span=tok.span)
        if tok.kind == "IDENT":
            self.advance()
            return StructType(tok.value, tok.span)
        raise ParseError(f"Expected type, got {tok.kind} ({tok.value!r})", tok.line, tok.col)

    # ------------------------------------------------------------------
    # Statements & Blocks
    # ------------------------------------------------------------------

    def parse_block(self, allow_tail_return: bool = False) -> list[Stmt]:
        self.expect("LBRACE")
        stmts: list[Stmt] = []
        while self.peek().kind != "RBRACE":
            if self.peek().kind == "EOF":
                tok = self.peek()
                raise ParseError("Unterminated block '{'", tok.line, tok.col)
            stmt = self.parse_stmt(allow_no_semi=True)
            stmts.append(stmt)
        self.expect("RBRACE")
        if allow_tail_return and stmts and isinstance(stmts[-1], ExprStmt):
            # Rust-style implicit return if the last expression had no trailing ';'
            # Handled cleanly: ExprStmt created without semi is flagged via attribute
            if getattr(stmts[-1], "_implicit_tail", False):
                tail = stmts.pop()
                assert isinstance(tail, ExprStmt)
                stmts.append(ReturnStmt(value=tail.expr, span=tail.span))
        return stmts

    def parse_stmt(self, allow_no_semi: bool = False) -> Stmt:
        with self._nested("_block_depth", MAX_BLOCK_DEPTH, "Statement"):
            return self._parse_stmt(allow_no_semi)

    def _parse_stmt(self, allow_no_semi: bool) -> Stmt:
        tok = self.peek()

        if tok.kind == "FORBIDDEN":
            self.advance()
            detail = self._consume_forbidden_tail()
            return ForbiddenStmt(keyword=tok.value, detail=detail, span=tok.span)

        if tok.kind == "LET":
            return self.parse_let_stmt()

        if tok.kind == "IF":
            return self.parse_if_stmt()

        if tok.kind == "WHILE":
            return self.parse_while_stmt()

        if tok.kind == "ASSERT":
            return self.parse_assert_stmt()

        if tok.kind == "RETURN":
            return self.parse_return_stmt()

        # Assignment or expression statement
        expr = self.parse_expr()
        if self.match("ASSIGN"):
            val = self.parse_expr()
            self.expect("SEMI", "expected ';' after assignment")
            return AssignStmt(target=expr, value=val, span=tok.span)

        if self.match("SEMI"):
            return ExprStmt(expr=expr, span=tok.span)

        if allow_no_semi and self.peek().kind == "RBRACE":
            stmt = ExprStmt(expr=expr, span=tok.span)
            setattr(stmt, "_implicit_tail", True)
            return stmt

        nxt = self.peek()
        raise ParseError(f"Expected ';' after expression, got {nxt.kind} ({nxt.value!r})", nxt.line, nxt.col)

    def parse_let_stmt(self) -> LetStmt:
        kw = self.expect("LET")
        mutable = bool(self.match("MUT"))
        if self.peek().kind == "FORBIDDEN":
            name_tok = self.advance()
        else:
            name_tok = self.expect("IDENT", "expected variable name after 'let'")
        type_ann: Optional[TypeNode] = None
        if self.match("COLON"):
            type_ann = self.parse_type()
        self.expect("ASSIGN", "expected '=' in let binding")
        value = self.parse_expr()
        self.expect("SEMI", "expected ';' after let statement")
        return LetStmt(name=name_tok.value, mutable=mutable, type_ann=type_ann, value=value, span=kw.span)

    def parse_if_stmt(self) -> IfStmt:
        # Collect the `else if` chain iteratively, then fold it into nested IfStmt nodes.
        arms: list[tuple[Token, Expr, list[Stmt]]] = []
        else_block: Optional[list[Stmt]] = None
        while True:
            kw = self.expect("IF")
            if len(arms) >= MAX_ELSE_IF_CHAIN:
                raise ParseError(f"'else if' chain longer than {MAX_ELSE_IF_CHAIN} arms", kw.line, kw.col)
            cond = self.parse_expr(allow_struct_lit=False)
            arms.append((kw, cond, self.parse_block()))
            if not self.match("ELSE"):
                break
            if self.peek().kind != "IF":
                else_block = self.parse_block()
                break
        for kw, cond, then_block in reversed(arms):
            stmt = IfStmt(cond=cond, then_block=then_block, else_block=else_block, span=kw.span)
            else_block = [stmt]
        return stmt

    def parse_while_stmt(self) -> WhileStmt:
        kw = self.expect("WHILE")
        cond = self.parse_expr(allow_struct_lit=False)
        invariants: list[Expr] = []
        decreases: Optional[Expr] = None

        # Header-style invariant/decreases before '{'
        while self.peek().kind in ("INVARIANT", "DECREASES"):
            if self.match("INVARIANT"):
                invariants.extend(self.parse_expr_clause_block())
            elif self.match("DECREASES"):
                d_tok = self.peek()
                d_clauses = self.parse_expr_clause_block()
                if len(d_clauses) != 1:
                    raise ParseError("decreases block must contain exactly one expression", d_tok.line, d_tok.col)
                if decreases is not None:
                    raise ParseError("duplicate decreases clause on while loop", d_tok.line, d_tok.col)
                decreases = d_clauses[0]

        self.expect("LBRACE")
        # Also accept body-prefix invariant/decreases inside '{ ... }'
        while self.peek().kind in ("INVARIANT", "DECREASES"):
            if self.match("INVARIANT"):
                invariants.extend(self.parse_expr_clause_block())
            elif self.match("DECREASES"):
                d_tok = self.peek()
                d_clauses = self.parse_expr_clause_block()
                if len(d_clauses) != 1:
                    raise ParseError("decreases block must contain exactly one expression", d_tok.line, d_tok.col)
                if decreases is not None:
                    raise ParseError("duplicate decreases clause on while loop", d_tok.line, d_tok.col)
                decreases = d_clauses[0]

        body: list[Stmt] = []
        while self.peek().kind != "RBRACE":
            if self.peek().kind == "EOF":
                raise ParseError("Unterminated while loop body", kw.line, kw.col)
            body.append(self.parse_stmt())
        self.expect("RBRACE")
        return WhileStmt(cond=cond, invariants=invariants, decreases=decreases, body=body, span=kw.span)

    def parse_assert_stmt(self) -> AssertStmt:
        kw = self.expect("ASSERT")
        if self.peek().kind == "LBRACE":
            clauses = self.parse_expr_clause_block()
            self.match("SEMI")
            if not clauses:
                raise ParseError("assert block cannot be empty", kw.line, kw.col)
            combined = clauses[0]
            for extra in clauses[1:]:
                combined = BinOp(op="&&", left=combined, right=extra, span=extra.span)
            return AssertStmt(expr=combined, span=kw.span)
        # Also tolerate assert(expr);
        self.expect("LPAREN", "expected '{' or '(' after assert")
        expr = self.parse_expr()
        self.expect("RPAREN")
        self.expect("SEMI")
        return AssertStmt(expr=expr, span=kw.span)

    def parse_return_stmt(self) -> ReturnStmt:
        kw = self.expect("RETURN")
        if self.match("SEMI"):
            return ReturnStmt(value=None, span=kw.span)
        value = self.parse_expr()
        self.expect("SEMI", "expected ';' after return expression")
        return ReturnStmt(value=value, span=kw.span)

    # ------------------------------------------------------------------
    # Expressions (precedence climbing)
    # ------------------------------------------------------------------

    def parse_expr(self, allow_struct_lit: bool = True) -> Expr:
        return self.parse_quantifier_or_implies(allow_struct_lit)

    def parse_quantifier_or_implies(self, allow_struct_lit: bool) -> Expr:
        with self._nested("_expr_depth", MAX_EXPR_DEPTH, "Expression"):
            return self._parse_quantifier_or_implies(allow_struct_lit)

    def _parse_quantifier_or_implies(self, allow_struct_lit: bool) -> Expr:
        tok = self.peek()
        if tok.kind in ("FORALL", "EXISTS"):
            self.advance()
            self.expect("PIPE", f"expected '|' after {tok.value}")
            binders: list[tuple[str, TypeNode]] = []
            while self.peek().kind != "PIPE":
                b_name = self.expect("IDENT", "expected quantifier variable name")
                self.expect("COLON")
                b_type = self.parse_type()
                binders.append((b_name.value, b_type))
                if not self.match("COMMA"):
                    break
            self.expect("PIPE", "expected closing '|' for quantifier binders")
            if not binders:
                raise ParseError("quantifier must bind at least one variable", tok.line, tok.col)
            body = self.parse_quantifier_or_implies(allow_struct_lit)
            return QuantifierExpr(kind=tok.value, binders=binders, body=body, span=tok.span)

        left = self.parse_or(allow_struct_lit)
        if self.match("IMPLIES"):
            # Right-associative implication
            right = self.parse_quantifier_or_implies(allow_struct_lit)
            return BinOp(op="==>", left=left, right=right, span=left.span)
        return left

    def parse_or(self, allow_struct_lit: bool) -> Expr:
        left = self.parse_and(allow_struct_lit)
        while self.match("OR"):
            right = self.parse_and(allow_struct_lit)
            left = BinOp(op="||", left=left, right=right, span=left.span)
        return left

    def parse_and(self, allow_struct_lit: bool) -> Expr:
        left = self.parse_comparison(allow_struct_lit)
        while self.match("AND"):
            right = self.parse_comparison(allow_struct_lit)
            left = BinOp(op="&&", left=left, right=right, span=left.span)
        return left

    def parse_comparison(self, allow_struct_lit: bool) -> Expr:
        comparisons = ("EQ", "NEQ", "LT", "LE", "GT", "GE")
        left = self.parse_additive(allow_struct_lit)
        if self.peek().kind in comparisons:
            op_tok = self.advance()
            right = self.parse_additive(allow_struct_lit)
            left = BinOp(op=op_tok.value, left=left, right=right, span=left.span)
            if self.peek().kind in comparisons:
                # `a == b == c` would silently mean `(a == b) == c`, a trap in a contract.
                tok = self.peek()
                raise ParseError("Comparisons cannot be chained; use '&&' or parentheses", tok.line, tok.col)
        return left

    def parse_additive(self, allow_struct_lit: bool) -> Expr:
        left = self.parse_multiplicative(allow_struct_lit)
        while self.peek().kind in ("PLUS", "MINUS"):
            op_tok = self.advance()
            right = self.parse_multiplicative(allow_struct_lit)
            left = BinOp(op=op_tok.value, left=left, right=right, span=left.span)
        return left

    def parse_multiplicative(self, allow_struct_lit: bool) -> Expr:
        left = self.parse_cast(allow_struct_lit)
        while self.peek().kind in ("STAR", "SLASH", "PERCENT"):
            op_tok = self.advance()
            right = self.parse_cast(allow_struct_lit)
            left = BinOp(op=op_tok.value, left=left, right=right, span=left.span)
        return left

    def parse_cast(self, allow_struct_lit: bool) -> Expr:
        expr = self.parse_unary(allow_struct_lit)
        while self.match("AS"):
            target_type = self.parse_type()
            expr = CastExpr(expr=expr, target_type=target_type, span=expr.span)
        return expr

    def parse_unary(self, allow_struct_lit: bool) -> Expr:
        tok = self.peek()
        if tok.kind in ("MINUS", "BANG"):
            self.advance()
            with self._nested("_expr_depth", MAX_EXPR_DEPTH, "Expression"):
                operand = self.parse_unary(allow_struct_lit)
            return UnaryOp(op=tok.value, operand=operand, span=tok.span)
        return self.parse_postfix(allow_struct_lit)

    def parse_postfix(self, allow_struct_lit: bool) -> Expr:
        expr = self.parse_primary(allow_struct_lit)
        while True:
            if self.match("LBRACKET"):
                idx = self.parse_expr(allow_struct_lit=True)
                self.expect("RBRACKET")
                expr = IndexExpr(target=expr, index=idx, span=expr.span)
            elif self.match("DOT"):
                if self.peek().kind == "FORBIDDEN":
                    f_tok = self.advance()
                else:
                    f_tok = self.expect("IDENT", "expected field name after '.'")
                expr = FieldExpr(target=expr, field=f_tok.value, span=expr.span)
            else:
                break
        return expr

    def _looks_like_struct_lit(self) -> bool:
        """Peek after IDENT to see if '{' starts a struct literal rather than a block."""
        if self.peek(0).kind != "LBRACE":
            return False
        if self.peek(1).kind == "RBRACE":
            return True
        return self.peek(1).kind in ("IDENT", "FORBIDDEN") and self.peek(2).kind == "COLON"

    def _looks_like_match_expr(self) -> bool:
        """Contextual `match <scrutinee> { ... }` check (keeps `match` usable as a variable name)."""
        tok = self.peek(0)
        if tok.kind != "IDENT" or tok.value != "match":
            return False
        nxt = self.peek(1)
        if nxt.kind in ("IDENT", "TRUE", "FALSE", "INT", "OLD"):
            return True
        if nxt.kind == "LPAREN":
            # Scan balanced parens and confirm `{` follows (distinguishes `match (x) { ... }` from call `match(x)`)
            depth = 0
            off = 1
            while True:
                t = self.peek(off)
                if t.kind == "EOF":
                    return False
                if t.kind == "LPAREN":
                    depth += 1
                elif t.kind == "RPAREN":
                    depth -= 1
                    if depth == 0:
                        return self.peek(off + 1).kind == "LBRACE"
                off += 1
        return False

    def parse_match_expr(self) -> MatchExpr:
        kw = self.expect("IDENT")
        scrutinee = self.parse_expr(allow_struct_lit=False)
        self.expect("LBRACE", "expected '{' after match scrutinee")
        arms: list[MatchArm] = []
        while self.peek().kind != "RBRACE":
            arm_tok = self.peek()
            if arm_tok.kind == "IDENT" and arm_tok.value == "_":
                self.advance()
                pattern: Optional[tuple[str, str]] = None
            else:
                e_tok = self.expect("IDENT", "expected Enum::Variant or '_' in match arm")
                self.expect("COLONCOLON", "expected '::' in enum pattern")
                v_tok = self.expect("IDENT", "expected variant name after '::'")
                pattern = (e_tok.value, v_tok.value)
            self.expect("FATARROW", "expected '=>' in match arm")
            body = self.parse_expr(allow_struct_lit=True)
            arms.append(MatchArm(pattern=pattern, body=body, span=arm_tok.span))
            if not self.match("COMMA"):
                break
        self.expect("RBRACE", "expected '}' closing match expression")
        if not arms:
            raise ParseError("match expression must have at least one arm", kw.line, kw.col)
        return MatchExpr(scrutinee=scrutinee, arms=arms, span=kw.span)

    def parse_primary(self, allow_struct_lit: bool) -> Expr:
        tok = self.peek()

        if tok.kind == "FORBIDDEN":
            self.advance()
            detail = self._consume_forbidden_tail(consume_semi=False)
            return ForbiddenExpr(keyword=tok.value, detail=detail, span=tok.span)

        if self._looks_like_match_expr():
            with self._nested("_expr_depth", MAX_EXPR_DEPTH, "Expression"):
                return self.parse_match_expr()

        if tok.kind == "MAP":
            self.advance()
            self.expect("LBRACE", "expected '{' after Map literal")
            entries: list[tuple[Expr, Expr]] = []
            while self.peek().kind != "RBRACE":
                k_expr = self.parse_expr(allow_struct_lit=True)
                self.expect("COLON", "expected ':' between Map literal key and value")
                v_expr = self.parse_expr(allow_struct_lit=True)
                entries.append((k_expr, v_expr))
                if not self.match("COMMA"):
                    break
            self.expect("RBRACE")
            return MapLit(entries=entries, span=tok.span)

        if tok.kind == "INT":
            self.advance()
            return IntLit(value=int(tok.value), span=tok.span)

        if tok.kind == "TRUE":
            self.advance()
            return BoolLit(value=True, span=tok.span)

        if tok.kind == "FALSE":
            self.advance()
            return BoolLit(value=False, span=tok.span)

        if tok.kind == "OLD":
            self.advance()
            self.expect("LPAREN", "expected '(' after old")
            inner = self.parse_expr(allow_struct_lit=True)
            self.expect("RPAREN", "expected ')' closing old(...)")
            return OldExpr(expr=inner, span=tok.span)

        if tok.kind == "IF":
            self.advance()
            cond = self.parse_expr(allow_struct_lit=False)
            self.expect("LBRACE")
            then_expr = self.parse_expr(allow_struct_lit=True)
            self.expect("RBRACE")
            self.expect("ELSE", "if-expression requires an else branch")
            if self.peek().kind == "IF":
                with self._nested("_expr_depth", MAX_EXPR_DEPTH, "Expression"):
                    else_expr = self.parse_primary(allow_struct_lit=True)
            else:
                self.expect("LBRACE")
                else_expr = self.parse_expr(allow_struct_lit=True)
                self.expect("RBRACE")
            return IfExpr(cond=cond, then_expr=then_expr, else_expr=else_expr, span=tok.span)

        if tok.kind == "LPAREN":
            self.advance()
            inner = self.parse_expr(allow_struct_lit=True)
            self.expect("RPAREN")
            return inner

        if tok.kind == "LBRACKET":
            self.advance()
            elements: list[Expr] = []
            while self.peek().kind != "RBRACKET":
                elements.append(self.parse_expr(allow_struct_lit=True))
                if not self.match("COMMA"):
                    break
            self.expect("RBRACKET")
            return ArrayLit(elements=elements, span=tok.span)

        if tok.kind == "IDENT":
            self.advance()
            # Enum variant literal: EnumName::Variant
            if self.match("COLONCOLON"):
                if self.peek().kind == "FORBIDDEN":
                    v_tok = self.advance()
                else:
                    v_tok = self.expect("IDENT", "expected enum variant name after '::'")
                return EnumLit(enum_name=tok.value, variant=v_tok.value, span=tok.span)

            # Function call: ident(args...)
            if self.match("LPAREN"):
                args: list[Expr] = []
                while self.peek().kind != "RPAREN":
                    args.append(self.parse_expr(allow_struct_lit=True))
                    if not self.match("COMMA"):
                        break
                self.expect("RPAREN")
                return CallExpr(callee=tok.value, args=args, span=tok.span)

            # Struct literal: StructName { field: expr, ... }
            if allow_struct_lit and self._looks_like_struct_lit():
                self.expect("LBRACE")
                fields: list[tuple[str, Expr]] = []
                while self.peek().kind != "RBRACE":
                    f_tok = self.expect("IDENT", "expected field name in struct literal")
                    self.expect("COLON")
                    f_val = self.parse_expr(allow_struct_lit=True)
                    fields.append((f_tok.value, f_val))
                    if not self.match("COMMA"):
                        break
                self.expect("RBRACE")
                return StructLit(struct_name=tok.value, fields=fields, span=tok.span)

            return VarExpr(name=tok.value, span=tok.span)

        raise ParseError(f"Unexpected token {tok.kind} ({tok.value!r}) in expression", tok.line, tok.col)


def _check_expression_depth(items: list[Item]) -> None:
    """Bound tree depth. Operator and postfix chains grow the tree without growing the parser's stack."""
    stack: list[tuple[object, int]] = [(item, 0) for item in items]
    while stack:
        node, depth = stack.pop()
        if isinstance(node, (list, tuple)):
            stack.extend((child, depth) for child in node)
        elif isinstance(node, (Item, Stmt, Expr, MatchArm)):
            if isinstance(node, Expr):
                depth += 1
                if depth > MAX_EXPR_DEPTH:
                    raise ParseError(
                        f"Expression nested deeper than {MAX_EXPR_DEPTH} levels", node.span.line, node.span.col
                    )
            stack.extend((child, depth) for child in vars(node).values())


def parse_source(source: str, source_path: Optional[str] = None) -> Program:
    tokens = tokenize(source)
    return Parser(tokens, source_path=source_path).parse_program()


def read_source(path: Path) -> str:
    """Read UTF-8 source text, reporting unreadable or undecodable files as a located LexError."""
    try:
        return path.read_text(encoding="utf-8")
    except UnicodeDecodeError as exc:
        raise LexError(f"File is not valid UTF-8 (byte offset {exc.start})", 1, 1) from exc
    except OSError as exc:
        raise LexError(f"Cannot read file: {exc.strerror or exc}", 1, 1) from exc
