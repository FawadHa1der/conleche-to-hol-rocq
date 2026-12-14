#!/usr/bin/env python3
"""Check and reproduce the Rocq metadata literals for the pinned checker PIE.

By default compare with rocq/X64CheckerELFBytes.v. Use --output FILE for
a fresh copy. This inspects bytes only and never executes the ELF or Rocq.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import struct

from inspect_x64_checker_layout import TEXT, END, TEXT_SHA, DATA, DATA_END, DATA_SHA
from inspect_x64_decline_image import ELF_SHA, require, sha


SOURCE = Path(__file__).resolve().parents[2] / 'rocq/X64CheckerELFBytes.v'
FILE_SIZE = 2711704
TEXT_OFFSET = 0x16D53C
# File offset, length, SHA-256 of the exact slice embedded in the module.
SLICES = {
    'header': (0, 680, '19a8fc2c9e1d32f01060fba884640a3ac3d9677671f244f9c5baece5ad46af95'),
    'dynamic': (0x281FC0, 416, 'cb93da18ec62e806d21e8a9734b034ce77780c4aa7052107238420d2a2a0c004'),
    'relas': (0x7C0, 840, '49eafd376379e46b47a4af2bdb2e934eada7bb5061875e7397a250774fc3a1d8'),
}
# Half-open ranges of 8-byte stores, including both RELATIVE target groups.
TARGET_RANGES = {
    6: ((0x284160, 0x284190),),
    7: ((0x2851B8, 0x285288),),
    8: ((0x283FB0, 0x283FC0), (0x285198, 0x2851A0)),
}


def file_offset(loads, start, size, flags):
    """Require exactly one covering file-backed mapping with the expected flags."""
    end = start + size
    matches = [p for p in loads if p[3] < end and start < p[3] + p[6]]
    require(0 <= start < end <= 2**64 and len(matches) == 1, 'missing or overlapping PT_LOAD')
    _, actual, offset, va, _, filesz, _, _ = matches[0]
    require(actual == flags and va <= start and end <= va + filesz, 'wrong mapping or permissions')
    return offset + start - va


def check_header(header):
    require(len(header) == 680 and header[:16] == b'\x7fELF\x02\x01\x01' + bytes(9),
            'expected 680 bytes of ELF64 LE headers')
    typ, cpu, version, entry, phoff, _, flags, size, stride, count, *_ = struct.unpack_from(
        '<HHIQQQIHHHHHH', header, 16)
    require((typ, cpu, version, entry, phoff, flags, size, stride, count) ==
            (3, 62, 1, 0x16DBD0, 64, 0, 64, 56, 11), 'wrong PIE header or program table')
    programs = list(struct.iter_unpack('<IIQQQQQQ', header[phoff:]))
    require([p for p in programs if p[0] == 6] ==
            [(6, 4, 64, 64, 64, 616, 616, 8)], 'wrong PT_PHDR')
    require([p for p in programs if p[0] == 2] ==
            [(2, 6, 0x281FC0, 0x283FC0, 0x283FC0, 416, 416, 8)], 'wrong PT_DYNAMIC')
    loads = [p for p in programs if p[0] == 1]
    require([p[1] for p in loads] == [4, 5, 6, 6], 'wrong PT_LOAD count or flags')
    previous = 0
    for _, _, offset, va, _, filesz, memsz, align in loads:
        require(previous <= va and 0 < filesz <= memsz and va + memsz <= 2**64
                and offset + filesz <= FILE_SIZE and align == 4096 and (va - offset) % align == 0,
                'invalid PT_LOAD interval or alignment')
        previous = va + memsz
    for va, size, flags, expected in ((0, 680, 4, 0), (0x283FC0, 416, 6, 0x281FC0),
                                      (0x7C0, 840, 4, 0x7C0), (DATA, DATA_END - DATA, 4, DATA),
                                      (TEXT, END - TEXT, 5, TEXT_OFFSET)):
        require(file_offset(loads, va, size, flags) == expected, 'wrong virtual to file offset')
    return loads


def check_dynamic(dynamic):
    require(len(dynamic) == 416, 'wrong PT_DYNAMIC size')
    entries = list(struct.iter_unpack('<qQ', dynamic))
    tags = dict(entries)
    require(entries[-1] == (0, 0) and len(tags) == len(entries), 'duplicate tag or missing DT_NULL')
    # Require the complete set, excluding alternative REL/RELR and text relocations.
    require(set(tags) == {0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 20, 21, 23, 25, 26, 27, 28,
                          0x6FFFFEF5, 0x6FFFFFF0, 0x6FFFFFF9, 0x6FFFFFFB, 0x6FFFFFFE, 0x6FFFFFFF},
            'unexpected dynamic tag')
    require(tags[0x6FFFFFFB] == 0x08000000, 'missing DF_1_PIE')
    require((tags[7], tags[8], tags[9], tags[0x6FFFFFF9]) == (0x7C0, 216, 24, 3),
            'wrong DT_RELA table')
    require((tags[23], tags[2], tags[20]) == (tags[7] + tags[8], 624, 7), 'wrong DT_JMPREL table')
    require((tags[6], tags[11], tags[0x6FFFFFF0]) == (0x2E8, 24, 0x5B8), 'wrong symbol table')
    return tags


def check_relas(relas, tags, loads):
    require(len(relas) == tags[8] + tags[2], 'wrong RELA byte count')
    symbols = (tags[0x6FFFFFF0] - tags[6]) // tags[11]
    expected = {addr: kind for kind, ranges in TARGET_RANGES.items()
                for lo, hi in ranges for addr in range(lo, hi, 8)}
    for i, (addr, info, addend) in enumerate(struct.iter_unpack('<QQq', relas)):
        kind, symbol = info & 0xFFFFFFFF, info >> 32
        require(kind in TARGET_RANGES, 'unsupported relocation type')
        wanted = 8 if i < tags[0x6FFFFFF9] else 6 if i * tags[9] < tags[8] else 7
        require(kind == wanted, 'unexpected relocation table or order')
        if kind == 8:
            require(symbol == 0 and any(p[3] <= addend < p[3] + p[6] for p in loads),
                    'invalid relative relocation')
        else:
            require(0 < symbol < symbols and addend == 0, 'invalid symbol relocation')
        require((addr + 8 <= TEXT or END <= addr) and (addr + 8 <= DATA or DATA_END <= addr),
                'relocation overlaps checker bytes')
        file_offset(loads, addr, 8, 6)
        require(expected.pop(addr, None) == kind, 'unexpected or repeated relocation target')
    require(not expected, 'missing relocation targets')


def extract(elf):
    require(len(elf) == FILE_SIZE and sha(elf) == ELF_SHA, 'wrong checker ELF identity')
    slices = {name: elf[offset:offset + n] for name, (offset, n, _) in SLICES.items()}
    loads = check_header(slices['header'])
    tags = check_dynamic(slices['dynamic'])
    check_relas(slices['relas'], tags, loads)
    require(sha(elf[TEXT_OFFSET:TEXT_OFFSET + END - TEXT]) == TEXT_SHA, 'wrong checker text')
    require(sha(elf[DATA:DATA_END]) == DATA_SHA, 'wrong checker rodata')
    for name, raw in slices.items():
        require(sha(raw) == SLICES[name][2], 'wrong ' + name + ' bytes')
    return slices


def render(slices):
    rows = [
        '(** Generated by verification/cloud/checker_elf_metadata.py.',
        f'    Checker ELF SHA-256 {ELF_SHA}.',
        '    Each row contains one complete ELF structure in file order. *)',
        'From Stdlib Require Import Lists.List ZArith.ZArith.',
        'From ConLeche Require Import X64Words.',
        'Import ListNotations X64Words.',
        'Open Scope Z_scope.',
        'Module X64CheckerELFBytes.',
    ]
    for name, sizes in [('header', [64] + [56] * 11), ('dynamic', [16] * 26), ('relas', [24] * 35)]:
        raw = slices[name]
        offset, length, digest = SLICES[name]
        require(sum(sizes) == len(raw) == length and sha(raw) == digest, 'bad literal ' + name)
        rows.extend(['', f'(** File offset {offset:#x}, {length} bytes. *)',
                     f'Definition {name} : list byte := List.concat ['])
        pos = 0
        for size in sizes:
            group = raw[pos:pos + size]
            pos += size
            line = ';\n         '.join(';'.join(map(str, group[i:i + 24])) for i in range(0, size, 24))
            rows.append(f'  map B [{line}]' + (';' if pos < length else ''))
        rows.append('].')
    rows.extend(['', 'End X64CheckerELFBytes.', ''])
    return '\n'.join(rows).encode('ascii')


def check(path, output=None):
    slices = extract(path.read_bytes())
    module = render(slices)
    if output is None:
        require(SOURCE.read_bytes() == module, 'Rocq metadata literals differ from the ELF')
    else:
        with output.open('xb') as f:
            f.write(module)
    counts = Counter(info & 0xFFFFFFFF for _, info, _ in struct.iter_unpack('<QQq', slices['relas']))
    return {
        'status': 'external_elf_metadata_inspection_only',
        'elf_sha256': ELF_SHA, 'elf_bytes': FILE_SIZE,
        'text_file_offset': TEXT_OFFSET, 'text_virtual_address': TEXT,
        'text_bytes': END - TEXT, 'text_sha256': TEXT_SHA, 'rodata_sha256': DATA_SHA,
        'metadata': {name: {'offset': off, 'bytes': n, 'sha256': digest}
                     for name, (off, n, digest) in SLICES.items()},
        'program_headers': 11, 'dynamic_entries': 26, 'relocations': sum(counts.values()),
        'relocations_by_type': {str(kind): count for kind, count in sorted(counts.items())},
        'target_ranges_end_exclusive': {str(kind): [list(pair) for pair in ranges]
                                        for kind, ranges in TARGET_RANGES.items()},
        'overlapping_relocations': 0, 'module_sha256': sha(module),
        'extractor_sha256': sha(Path(__file__).read_bytes()),
        'proof_acceptance': False, 'full_port_complete': False,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--elf', type=Path, required=True)
    parser.add_argument('--output', type=Path, help='write a new .v file instead of comparing')
    args = parser.parse_args()
    print(json.dumps(check(args.elf, args.output), indent=2))


if __name__ == '__main__':
    main()
