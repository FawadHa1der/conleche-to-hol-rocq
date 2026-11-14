#!/usr/bin/env python3
"""Check the literal chains and keyAt switch against the pinned Fast source.

This is a source-transcription check, separate from the Rocq semantic proofs.
It does not modify any source or infer a classifier from the reference table.
"""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[2]
FAST = ROOT / 'upstream-con-leche/ConLeche/Frontend/Scan/Fast.lean'
EXPECTED_FAST_SHA = '325e8615e08e057e881ccc00f3b161debf59dc9810105953972b8c7cf37e6e33'
fast = FAST.read_text()
assert hashlib.sha256(FAST.read_bytes()).hexdigest() == EXPECTED_FAST_SHA
natural = (ROOT / 'port/rocq/ScanFastKey.v').read_text()
word = (ROOT / 'port/rocq/ScanFastKeyWord.v').read_text()


def compact(text):
    return re.sub(r'\s+', '', text)


def definition(text, marker, following):
    return text.split(marker, 1)[1].split(following, 1)[0].split(':=', 1)[1].strip()


literal_sources = {}
for n in range(1, 11):
    original = definition(fast, f'def lit{n} ', '/--')
    original = re.sub(r'--[^\n]*', '', original).strip()
    literal_sources[str(n)] = hashlib.sha256(original.encode()).hexdigest()
    # Each parsed source equality is retained, in source left-to-right order.
    parts = [part.strip() for part in original.split('&&')]
    expected_parts = []
    for offset, part in enumerate(parts):
        at = 'i' if offset == 0 else f'(i + {offset})'
        assert compact(part) == compact(f'byteAt b {at} == c{offset}')
        expected_parts.append(f'(ScanCursor.byteAt b {at} =? c{offset})')
    assert len(parts) == n
    expected = ' && '.join(expected_parts) + '.'
    actual = definition(natural, f'Definition lit{n} ', '\nDefinition')
    assert compact(actual) == compact(expected), ('natural literal', n)
    expected_word = re.sub(r'ScanCursor.byteAt b \(i \+ (\d+)\)',
                           r'ScanCursor.byteAt b (add width i \1)', expected)
    actual_word = definition(word, f'Definition lit{n} ', '\nDefinition')
    assert compact(actual_word) == compact(expected_word), ('word literal', n)

original_key = definition(fast, 'def keyAt ', '/-- The position of a key')
source_body_hash = hashlib.sha256(original_key.encode()).hexdigest()
body = re.sub(r'--[^\n]*', '', original_key).strip()
body = body.replace('let j := i + 1 + 1', 'let j := i + 1 + 1 in')
body = body.replace('match byteAt', 'match ScanCursor.byteAt')
body = re.sub(r'kl == (\d+)', r'(kl =? \1)', body)
body = re.sub(r'\.(k\w+)', r'\1', body) + '\nend.'
actual = definition(natural, 'Definition keyAt ', '\nEnd ScanFastKey.')
assert compact(actual) == compact(body), 'natural key dispatch'
body_word = body.replace('let j := i + 1 + 1 in', 'let j := add width (add width i 1) 1 in')
body_word = body_word.replace('ScanCursor.byteAt b (i + 1)', 'ScanCursor.byteAt b (add width i 1)')
body_word = re.sub(r'(lit\d+) b j', r'\1 width b j', body_word)
actual_word = definition(word, 'Definition keyAt ', '\nEnd ScanFastKeyWord.')
assert compact(actual_word) == compact(body_word), 'word key dispatch'

heads = re.findall(r'^  \| (\d+) =>', original_key, re.M)
known = re.findall(r'\.(k\w+)', original_key)
known = [key for key in known if key != 'kUnknown']
assert len(heads) == 19 and len(known) == 65 and len(set(known)) == 65
print(json.dumps({
    'status': 'passed',
    'pinned_source_sha256': EXPECTED_FAST_SHA,
    'keyAt_source_body_sha256': source_body_hash,
    'literal_expression_sha256': literal_sources,
    'first_byte_branches': list(map(int, heads)),
    'known_key_count': len(known),
    'direct_literal_and_dispatch_transcriptions': ['ScanFastKey.v', 'ScanFastKeyWord.v'],
    'scope': 'Every literal equality, first-byte branch, length test, candidate order, and default result matches the pinned keyAt body. Word variant makes USize addition modulo explicit.'
}, indent=2))
