"""Verifyier-zeta: Mini Rust-like formal verification language and plugin bus (v0.2)."""

import sys

__version__ = "0.2.0"

# Every pass is recursive. parser.py bounds the tree depth, and this gives those bounded passes
# enough headroom that they never hit CPython's default limit of 1000 frames.
sys.setrecursionlimit(max(sys.getrecursionlimit(), 10_000))
