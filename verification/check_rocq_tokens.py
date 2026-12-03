#!/usr/bin/env python3
"""Reject the replay gate's forbidden Rocq tokens outside comments and strings.

This is a lexical preflight, not a proof or assumption audit. The compiler and
independent kernel checker remain required. Comments nest; strings (including
strings in comments) use doubled quotes, as in Rocq 9.2's parsing/cLexer.ml.
Malformed comments/strings fail closed instead of hiding the remaining source.
"""
from __future__ import annotations

import argparse
from bisect import bisect_right
from pathlib import Path
import re
import sys

FORBIDDEN = frozenset({"Admitted", "Axiom", "Parameter"})
LEXEME = re.compile(r'\(\*|\*\)|"|[^\W\d][\w\']*', re.UNICODE)


class LexicalError(ValueError):
    pass


def forbidden_tokens(source: str) -> list[tuple[int, str]]:
    """Return (one-based line, token), or raise on unterminated lexical input."""
    newlines = [i for i, c in enumerate(source) if c == "\n"]
    line = lambda offset: bisect_right(newlines, offset) + 1
    found = []
    comments: list[int] = []
    pos = 0
    while match := LEXEME.search(source, pos):
        token = match.group()
        pos = match.end()
        if token == '"':
            start = match.start()
            while True:
                closing = source.find('"', pos)
                if closing < 0:
                    raise LexicalError(f"line {line(start)}: unterminated string")
                pos = closing + 1
                if pos < len(source) and source[pos] == '"':
                    pos += 1
                    continue
                break
        elif token == "(*":
            comments.append(match.start())
        elif token == "*)":
            if not comments:
                raise LexicalError(f"line {line(match.start())}: unmatched comment terminator")
            comments.pop()
        elif not comments and token in FORBIDDEN:
            found.append((line(match.start()), token))
    if comments:
        raise LexicalError(f"line {line(comments[-1])}: unterminated comment")
    return found


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sources", nargs="+", type=Path)
    args = parser.parse_args()
    failed = False
    for path in args.sources:
        try:
            matches = forbidden_tokens(path.read_text(encoding="utf-8"))
        except (OSError, UnicodeError, LexicalError) as error:
            print(f"ERROR: {path}: {error}", file=sys.stderr)
            failed = True
            continue
        for number, token in matches:
            print(f"ERROR: {path}:{number}: forbidden Rocq token {token}", file=sys.stderr)
            failed = True
    if not failed:
        print(f"[PASS] No Admitted, Axiom, or Parameter tokens outside comments/strings in {len(args.sources)} Rocq sources")
    return int(failed)


if __name__ == "__main__":
    raise SystemExit(main())
