#!/usr/bin/env python3
"""Read back all four file slices from the literal Rocq sources.

Check the byte-for-byte identification used by X64ELFMapping.CheckerFile.
No assembler, objdump, source generator or proof tool is invoked. The
comparison is external evidence, not a theorem about artifact identity.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
PLAN = HERE / 'evidence/x64-checker-chunks-v1/group-manifest.json'
PLAN_SHA = '2f0220e840c93c6039af479f1ba8a33b8835eaeb91a6e5ba2b6069bdea695b7e'
LITERALS = HERE.parents[1] / 'rocq/X64CheckerELFBytes.v'
META_SHA = '23193c8b5e7eaa1937b5eab2ab3b05bce382d9ed3904d239cbaefc5df13bc6ff'
OFFSET = {'header': 0, 'relas': 1984, 'text': 1496380, 'dynamic': 2629568}
LENGTH = {'header': 680, 'relas': 840, 'text': 1132694, 'dynamic': 416}
ROW = re.compile(r'\[\]|map B \[([0-9]+(?:;[0-9]+)*)\]')


def sha(data):
    return hashlib.sha256(data).hexdigest()


def check(ok, error):
    if not ok:
        raise ValueError(error)


def pinned(path, digest):
    raw = path.read_bytes()
    check(sha(raw) == digest, 'changed input ' + str(path))
    return raw


def decimal(s):
    n = int(s)
    check(0 <= n <= 255 and s == str(n), 'noncanonical byte')
    return n


def read_rows(source):
    """Accept only the nested list syntax used in the grouped sources."""
    start = 'Definition rows : list (list byte) := List.concat [\n  [\n    '
    check(source.count(start) == 1, 'missing row table')
    rows, terminator, _ = source.partition(start)[2].partition('\n  ]\n].\n')
    check(terminator, 'unterminated row table')
    blocks = rows.split('\n  ];\n  [\n    ')
    for i, block in enumerate(blocks):
        parts = block.split(';\n    ')
        check(len(parts) == 64 or i == len(blocks) - 1 and 0 < len(parts) < 64, 'bad grouping')
        for value in parts:
            match = ROW.fullmatch(value)
            check(match, 'unexpected row expression')
            row = bytes(map(decimal, match[1].split(';'))) if match[1] else b''
            check(len(row) <= 15, 'overlong instruction')
            yield row


def read_text(groups, plan):
    raw, widths, count = bytearray(), bytearray(), 0
    for i, unit in enumerate(plan['modules']):
        name = f'X64CheckerGroup{i:03d}.v'
        check(unit['file'] == name, 'wrong module order')
        source = pinned(groups / name, unit['sha256']).decode('ascii')
        members = source.split('\nModule X64CheckerBytes')[1:]
        check(len(members) == len(unit['members']), 'missing member')
        for part in members:
            tag = f'{count:04d}'
            check(part.startswith(tag + '.\n') and
                  f'Definition startAddress : Z := {1500476 + len(raw)}.\n' in part and
                  f'X64LinkedBlocks.Block chunk{tag} targets rows.' in part, 'wrong chunk ' + tag)
            for row in read_rows(part):
                widths.append(len(row))
                raw.extend(row)
            count += 1
    check(count == 453 and len(widths) == 226191 and widths.count(0) == 19297, 'incomplete rows')
    check(sha(widths) == plan['tables_sha256']['widths.u8'], 'wrong directive boundaries')
    check(sha(raw) == plan['tables_sha256']['text.bin'], 'wrong linked text')
    return bytes(raw)


def read_metadata():
    source = pinned(LITERALS, META_SHA).decode('ascii')
    tables = re.findall(r'Definition (\w+) : list byte := List.concat \[\n  (.*?)\n\]\.', source, re.S)
    check([name for name, _ in tables] == ['header', 'dynamic', 'relas'], 'wrong metadata tables')
    result = {}
    for name, body in tables:
        raw = bytearray()
        for row in re.split(r';\n  (?=map B )', body):
            group = ROW.fullmatch(re.sub(r';\s+', ';', row))
            check(group and group[1], 'bad metadata literal')
            raw.extend(map(decimal, group[1].split(';')))
        result[name] = bytes(raw)
    return result


def compare(elf, slices):
    check(set(slices) == set(OFFSET) and len(elf) == 2711704, 'wrong file extent or fields')
    after = bytearray(elf)
    for name, pos in OFFSET.items():
        data = slices[name]
        check(len(data) == LENGTH[name], 'wrong size of ' + name)
        check(elf[pos:pos + len(data)] == data, 'different ' + name)
        after[pos:pos + len(data)] = data
    check(after == elf, 'file changed')


def inspect(elf, groups):
    plan = json.loads(pinned(PLAN, PLAN_SHA))
    raw = pinned(elf, plan['elf_sha256'])
    slices = dict(read_metadata(), text=read_text(groups, plan))
    compare(raw, slices)
    return dict(elf_sha256=sha(raw), group_manifest_sha256=PLAN_SHA, metadata_sha256=META_SHA,
                comparison_sha256=sha(Path(__file__).read_bytes()), file_bytes=len(raw),
                compared_bytes=sum(LENGTH.values()), other_bytes=len(raw) - sum(LENGTH.values()),
                slices={k: dict(file_offset=OFFSET[k], length=len(v), sha256=sha(v))
                        for k, v in slices.items()},
                chunks=453, directives=226191, complete_file_unchanged=True,
                proof_acceptance=False, full_port_complete=False)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--elf', type=Path, required=True)
    parser.add_argument('--groups', type=Path, required=True)
    print(json.dumps(inspect(**vars(parser.parse_args())), indent=2, sort_keys=True))
