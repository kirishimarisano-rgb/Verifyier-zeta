"""Lexer for the Zeta (.zeta / .zeta.spec) verification language."""

from __future__ import annotations

from dataclasses import dataclass

from zeta.ast_nodes import FORBIDDEN_KEYWORDS, Span


class LexError(Exception):
    def __init__(self, message: str, line: int, col: int) -> None:
        super().__init__(f"Lex error at {line}:{col}: {message}")
        self.message = message
        self.line = line
        self.col = col


@dataclass(frozen=True)
class Token:
    kind: str
    value: str
    line: int
    col: int

    @property
    def span(self) -> Span:
        return Span(self.line, self.col)


KEYWORDS: dict[str, str] = {
    "fn": "FN",
    "spec": "SPEC",
    "struct": "STRUCT",
    "let": "LET",
    "mut": "MUT",
    "if": "IF",
    "else": "ELSE",
    "while": "WHILE",
    "return": "RETURN",
    "requires": "REQUIRES",
    "ensures": "ENSURES",
    "invariant": "INVARIANT",
    "decreases": "DECREASES",
    "assert": "ASSERT",
    "forall": "FORALL",
    "exists": "EXISTS",
    "old": "OLD",
    "as": "AS",
    "true": "TRUE",
    "false": "FALSE",
    "int": "TYPE_PRIM",
    "i64": "TYPE_PRIM",
    "u64": "TYPE_PRIM",
    "i32": "TYPE_PRIM",
    "u32": "TYPE_PRIM",
    "bool": "TYPE_PRIM",
    "Array": "ARRAY",
}

MULTI_CHAR_OPS: list[tuple[str, str]] = [
    ("==>", "IMPLIES"),
    ("->", "ARROW"),
    ("==", "EQ"),
    ("!=", "NEQ"),
    ("<=", "LE"),
    (">=", "GE"),
    ("&&", "AND"),
    ("||", "OR"),
]

SINGLE_CHAR_TOKENS: dict[str, str] = {
    "+": "PLUS",
    "-": "MINUS",
    "*": "STAR",
    "/": "SLASH",
    "%": "PERCENT",
    "!": "BANG",
    "<": "LT",
    ">": "GT",
    "=": "ASSIGN",
    "(": "LPAREN",
    ")": "RPAREN",
    "{": "LBRACE",
    "}": "RBRACE",
    "[": "LBRACKET",
    "]": "RBRACKET",
    ",": "COMMA",
    ";": "SEMI",
    ":": "COLON",
    ".": "DOT",
    "|": "PIPE",
}


def tokenize(source: str) -> list[Token]:
    tokens: list[Token] = []
    n = len(source)
    i = 0
    line = 1
    col = 1

    while i < n:
        ch = source[i]

        # Whitespace
        if ch in " \t\r":
            i += 1
            col += 1
            continue
        if ch == "\n":
            i += 1
            line += 1
            col = 1
            continue

        # Line comment //
        if ch == "/" and i + 1 < n and source[i + 1] == "/":
            i += 2
            col += 2
            while i < n and source[i] != "\n":
                i += 1
                col += 1
            continue

        # Block comment /* ... */ (supports nesting)
        if ch == "/" and i + 1 < n and source[i + 1] == "*":
            start_line, start_col = line, col
            i += 2
            col += 2
            depth = 1
            while i < n and depth > 0:
                if source[i] == "/" and i + 1 < n and source[i + 1] == "*":
                    depth += 1
                    i += 2
                    col += 2
                elif source[i] == "*" and i + 1 < n and source[i + 1] == "/":
                    depth -= 1
                    i += 2
                    col += 2
                elif source[i] == "\n":
                    i += 1
                    line += 1
                    col = 1
                else:
                    i += 1
                    col += 1
            if depth != 0:
                raise LexError("Unterminated block comment", start_line, start_col)
            continue

        # String literal (allowed in lexer so forbidden constructs like panic("...") parse cleanly)
        if ch == '"':
            start_line, start_col = line, col
            i += 1
            col += 1
            buf: list[str] = []
            while i < n and source[i] != '"':
                if source[i] == "\\" and i + 1 < n:
                    buf.append(source[i : i + 2])
                    i += 2
                    col += 2
                elif source[i] == "\n":
                    raise LexError("Unterminated string literal", start_line, start_col)
                else:
                    buf.append(source[i])
                    i += 1
                    col += 1
            if i >= n:
                raise LexError("Unterminated string literal", start_line, start_col)
            i += 1
            col += 1
            tokens.append(Token("STRING", "".join(buf), start_line, start_col))
            continue

        # Integer literal (allows underscores like 1_000_000)
        if ch.isdigit():
            start_line, start_col = line, col
            start = i
            while i < n and (source[i].isdigit() or source[i] == "_"):
                i += 1
                col += 1
            raw = source[start:i]
            clean = raw.replace("_", "")
            if not clean:
                raise LexError(f"Invalid integer literal {raw!r}", start_line, start_col)
            tokens.append(Token("INT", clean, start_line, start_col))
            continue

        # Identifiers / keywords / forbidden keywords (ASCII-only to block Unicode homoglyph spoofing)
        if ch.isascii() and (ch.isalpha() or ch == "_"):
            start_line, start_col = line, col
            start = i
            while i < n and source[i].isascii() and (source[i].isalnum() or source[i] == "_"):
                i += 1
                col += 1
            word = source[start:i]
            if word in FORBIDDEN_KEYWORDS:
                tokens.append(Token("FORBIDDEN", word, start_line, start_col))
            elif word in KEYWORDS:
                tokens.append(Token(KEYWORDS[word], word, start_line, start_col))
            else:
                tokens.append(Token("IDENT", word, start_line, start_col))
            continue

        # Multi-character operators
        matched_multi = False
        for op_str, op_kind in MULTI_CHAR_OPS:
            if source.startswith(op_str, i):
                tokens.append(Token(op_kind, op_str, line, col))
                i += len(op_str)
                col += len(op_str)
                matched_multi = True
                break
        if matched_multi:
            continue

        # Single-character tokens
        if ch in SINGLE_CHAR_TOKENS:
            tokens.append(Token(SINGLE_CHAR_TOKENS[ch], ch, line, col))
            i += 1
            col += 1
            continue

        raise LexError(f"Unexpected character {ch!r}", line, col)

    tokens.append(Token("EOF", "", line, col))
    return tokens
