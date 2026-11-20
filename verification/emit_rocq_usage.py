#!/usr/bin/env python3
"""Embed the exact pinned Main.lean usage string as Unicode scalar content."""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT.parent / 'upstream-con-leche/Main.lean'
OUTPUT = ROOT / 'rocq/SourceCliUsage.v'


def render(data: bytes) -> str:
    source = data.decode('utf-8')
    start = 'def usage : String := String.intercalate "\\n" ['
    if source.count(start) != 1:
        raise ValueError('Expected one literal usage definition')
    block = source.split(start, 1)[1].split('\n\nstructure Args where', 1)[0]
    values = []
    closed = False
    for row in block.splitlines():
        row = row.strip()
        if not row:
            continue
        if closed:
            raise ValueError('Unexpected text after usage list')
        value, end = json.JSONDecoder().raw_decode(row)
        if not isinstance(value, str) or row[end:] not in (',', ']'):
            raise ValueError('Usage must remain a literal string list')
        if '\\' in row[:end]:
            raise ValueError('Review Lean/JSON escape compatibility before changing usage')
        closed = row[end:] == ']'
        values.append(value)
    if not closed or not values:
        raise ValueError('Unclosed or empty usage list')
    rows = ['[' + ';'.join(str(ord(c)) for c in line) + ']' for line in values]
    return ('(** Generated from pinned Main.lean by verification/emit_rocq_usage.py.\n'
            f'    Source SHA256: {hashlib.sha256(data).hexdigest()}.\n'
            '    Unicode scalar values, matching SourceCliArgs.Text. *)\n'
            'From Stdlib Require Import Lists.List.\n'
            'From ConLeche Require Import SourceStats.\n'
            'Import ListNotations.\nModule SourceCliUsage.\n'
            'Definition lines : list(list nat) := [\n  ' + ';\n  '.join(rows) + '].\n'
            'Definition text := SourceStats.intercalate [10] lines.\n'
            'Definition line := text ++ [10].\n'
            'End SourceCliUsage.\n')


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    expected = render(SOURCE.read_bytes())
    if args.check:
        if not OUTPUT.exists() or OUTPUT.read_text() != expected:
            raise SystemExit('Rocq usage differs from pinned Main.lean')
        print('Rocq usage matches pinned Main.lean exactly')
    else:
        OUTPUT.write_text(expected)


if __name__ == '__main__':
    main()
