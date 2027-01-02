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
    "enum": "ENUM",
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
    "Map": "MAP",
}

MULTI_CHAR_OPS: list[tuple[str, str]] = [
    ("==>", "IMPLIES"),
    ("=>", "FATARROW"),
    ("::", "COLONCOLON"),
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


MAX_INT_DIGITS = 1000

# Characters that make an editor or terminal show something other than what the lexer reads.
# They are refused even inside comments: reviewers approve contracts by eye.
_DECEPTIVE_CHARS: frozenset[str] = frozenset(
    "\u061c\u200e\u200f\u202a\u202b\u202c\u202d\u202e\u2066\u2067\u2068\u2069"  # bidi controls
    "\u2028\u2029"  # Unicode line breaks the lexer does not treat as line breaks
)


def _is_digit(ch: str) -> bool:
    # str.isdigit() also accepts non-ASCII digits such as U+09EA, which reads like an 8 but means 4.
    return "0" <= ch <= "9"


def _normalize(source: str) -> str:
    """Drop one leading BOM, unify line endings, and refuse deceptive characters."""
    source = source.removeprefix("\ufeff").replace("\r\n", "\n").replace("\r", "\n")
    for line_no, text in enumerate(source.split("\n"), start=1):
        for col, ch in enumerate(text, start=1):
            control = (ch < " " and ch != "\t") or "\x7f" <= ch <= "\x9f"
            if control or ch in _DECEPTIVE_CHARS:
                raise LexError(f"Disallowed control or bidirectional character U+{ord(ch):04X}", line_no, col)
    return source


def tokenize(source: str) -> list[Token]:
    source = _normalize(source)
    tokens: list[Token] = []
    n = len(source)
    i = 0
    line = 1
    col = 1

    while i < n:
        ch = source[i]

        # Whitespace
        if ch in " \t":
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
                if source[i] == "\\" and i + 1 < n and source[i + 1] != "\n":
                    buf.append(source[i : i + 2])
                    i += 2
                    col += 2
                elif source[i] == "\n" or source[i : i + 2] == "\\\n":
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
        if _is_digit(ch):
            start_line, start_col = line, col
            start = i
            while i < n and (_is_digit(source[i]) or source[i] == "_"):
                i += 1
                col += 1
            if i < n and source[i].isascii() and source[i].isalpha():
                raise LexError("Integer literals are decimal and take no suffix", start_line, start_col)
            clean = source[start:i].replace("_", "")
            if len(clean) > MAX_INT_DIGITS:
                raise LexError(f"Integer literal exceeds {MAX_INT_DIGITS} digits", start_line, start_col)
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
