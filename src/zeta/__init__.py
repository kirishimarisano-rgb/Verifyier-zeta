"""Verifyier-zeta: Mini Rust-like formal verification language (v0.1)."""

import sys

__version__ = "0.1.0"

# Every pass is recursive. parser.py bounds the tree depth, and this gives those bounded passes
# enough headroom that they never hit CPython's default limit of 1000 frames.
sys.setrecursionlimit(max(sys.getrecursionlimit(), 10_000))
