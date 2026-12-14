#!/usr/bin/env python3
"""Cross-check the complete ca_setup descriptor stores, tail and decline bytes.

Read the generated checker table, reconstruct abiVals at arbitrary precision,
then encode each expected store group and compare every instruction against
the assembly, generated setup chunk and file-backed ELF image. This is a
finite artifact check. The runtime proof is separate.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import struct

from inspect_x64_setup_guard import END, DECLINE, check as check_guard, require, sha

TAIL = 0x1AE871
ENTER = 0x1AE892
SLOT = 1 << 35
TABLE_SHA = '066f6b84ccc5549b14e661ab9a77fdee5f3573c4a2b73edefe8fb52214c715aa'
CHUNK_SHA = '222d43f77cb5a942d97af92a14b9256fd7434554f1b84ca4e634fb72c19d3725'


def table_values(source):
    """Specialize AguaLAbiStores.abiVals to this two-buffer table."""
    def entries(start, end, pattern):
        body = source.split(start, 1)[1].split(end, 1)[0]
        for item in body.split(';'):
            match = re.fullmatch(pattern, item)
            require(match is not None, 'bad table element ' + item[:64])
            yield match.groups()

    arrays = [(int(a), hi == 'true') for a, hi in entries(
        'Definition checkerArrays : list AguaL.tiered := [', '].',
        r'AguaL.Tiered (\d+)%nat (false|true)')]
    rom = bytes(int(b) for b, in entries('Definition checkerRom : list byte := [', '].', r'B (\d+)%Z'))
    mins = [(int(k), int(n)) for k, n in entries('mins:=[', ']', r'\((\d+)%N,(\d+)%nat\)')]
    require(len(mins) == len(dict(mins)), 'duplicate minimum key')
    require('nb:=2%nat; nw:=181%nat; arrAt:=checkerArrays;' in source and
            len(arrays) == 183 and len(set(arrays)) == 183, 'unexpected array layout')
    require('rom:=checkerRom;' in source and 'romLen:=38474%nat;' in source and
            len(rom) == 38474, 'unexpected ROM')
    require('tbl:=Some (1%nat,43072%nat);' in source and arrays[-1] == (1, False),
            'missing final table-relative array')
    bases = [('reg', 'rdi'), ('reg', 'rdx')]
    lengths = [('reg', 'rsi'), ('reg', 'rcx')]
    lengths32 = [('imm', 0), ('imm', 0)]
    sizes = dict(mins)
    for p, (a, hi) in enumerate(arrays[2:], 2):
        relative = (a, hi) == (1, False)
        size = sizes.get(2 * a + hi, 0) if relative else 2**32
        bases.append(('addr', 43072 if relative else SLOT * p))
        lengths.append(('imm', size))
        lengths32.append(('imm', 2 * size))
    # A short last word has zero high bytes.
    words = [('imm', int.from_bytes(rom[i:i + 8], 'little')) for i in range(0, len(rom), 8)]
    values = [('addr', SLOT + 2**30), ('addr', SLOT)] + bases + lengths + lengths32 + words
    return values, rom


def encoding(offset, kind, value):
    """Canonical encodings present in this artifact, with destination based on R8."""
    steps = []
    if kind == 'reg':
        reg, family = value, 'register'
    else:
        require(0 <= value < 2**63 and kind in ('imm', 'addr'), 'unsupported payload')
        reg = 'rax'
        if value < 2**31:
            payload = b'\x48\xc7\xc0' + struct.pack('<i', value)
            family = kind + '32'
        else:
            payload = b'\x48\xb8' + struct.pack('<Q', value)
            family = kind + '64'
        steps.append((f'movq ${value}, %rax', payload))
        if kind == 'addr':
            steps.append(('addq %r8, %rax', b'\x4c\x01\xc0'))
    code = {'rax': 0, 'rcx': 1, 'rdx': 2, 'rsi': 6, 'rdi': 7}[reg]
    if offset == 0:
        mod, displacement = 0, b''
    elif offset < 128:
        mod, displacement = 1, struct.pack('<b', offset)
    else:
        mod, displacement = 2, struct.pack('<i', offset)
    operand = (str(offset) if offset else '') + '(%r8)'
    steps.append((f'movq %{reg}, {operand}', bytes((0x49, 0x89, (mod << 6) | (code << 3))) + displacement))
    return family, steps


def check_range(elf, count):
    """The guard inspection established the relocation kinds and section bounds."""
    shoff, = struct.unpack_from('<Q', elf, 40)
    shnum, = struct.unpack_from('<H', elf, 60)
    sections = [struct.unpack_from('<IIQQQQIIQQ', elf, shoff + i * 64) for i in range(shnum)]
    found = []
    inspected = 0
    for section in sections:
        kind, start, size, stride = section[1], section[4], section[5], section[9]
        if kind in (2, 11):
            strings = sections[section[6]]
            names = elf[strings[4]:strings[4] + strings[5]]
            for pos in range(start, start + size, stride):
                index, _, _, defined, value, _ = struct.unpack_from('<IBBHQQ', elf, pos)
                if names[index:names.index(0, index)] == b'ca_enter' and 0 < defined < shnum:
                    found.append(value)
        if kind in (4, 9):
            for pos in range(start, start + size, stride):
                target, = struct.unpack_from('<Q', elf, pos)
                require(target + 8 <= END or ENTER <= target, 'relocation overlaps setup')
                inspected += 1
    require(found == [ENTER] and inspected == count, 'entry symbol or relocation census changed')


def verify_lines(values, lines, image):
    cursor, index = 0, 0
    counts = Counter()
    groups = []

    def consume(expected, code):
        nonlocal index, cursor
        require(index < len(lines) and lines[index] == expected,
                f'assembly mismatch at {END + cursor:#x}, expected {expected}')
        require(image[cursor:cursor + len(code)] == code, f'ELF mismatch at {END + cursor:#x}')
        index += 1
        cursor += len(code)

    for i, (kind, value) in enumerate(values):
        start = cursor
        family, instructions = encoding(8 * i, kind, value)
        for text, code in instructions:
            consume(text, code)
        counts[family] += 1
        groups.append([start, cursor - start, 8 * i, family, value])
    require(END + cursor == TAIL and len(groups) == 5361, 'store boundary changed')
    store_steps = index
    consume('movq %r8, %rdi', b'\x4c\x89\xc7')
    consume('movq $4611686018427387902, %rsi', b'\x48\xbe' + struct.pack('<Q', 2**62 - 2))
    consume('jmp ca_enter', b'\xe9' + struct.pack('<i', ENTER - (END + cursor + 5)))
    require(END + cursor == DECLINE and lines[index] == 'ca_abi_decline:', 'decline boundary changed')
    index += 1
    consume('movq $0, %rax', bytes.fromhex('48c7c000000000'))
    consume('movq $1, %rdx', bytes.fromhex('48c7c201000000'))
    consume('ret', b'\xc3')
    require(index == len(lines) and cursor == len(image) == ENTER - END, 'unconsumed lines or bytes')
    return groups, counts, store_steps


def check(elf, assembly, generated):
    guard = check_guard(elf, assembly)
    binary = elf.read_bytes()
    asm = assembly.read_bytes()
    require(sha(binary) == guard['elf_sha256'] and sha(asm) == guard['assembly_sha256'], 'changed artifact')
    check_range(binary, guard['dynamic_relocations_inspected'])
    table = (generated / 'AguaCheckerTable.v').read_bytes()
    chunk = (generated / 'AguaCheckerAbiCode.v').read_bytes()
    require(sha(table) == TABLE_SHA and sha(chunk) == CHUNK_SHA, 'changed generated source')
    values, rom = table_values(table.decode('ascii'))
    lines = asm.decode('ascii').splitlines()
    start, end = lines.index('ca_setup:'), lines.index('ca_enter:')
    source = chunk.decode('ascii').split('Definition checkerSetupSource : list string := [', 1)[1]
    statements = source.split('].', 1)[0].strip().split(';\n')
    require(statements == ['"' + line + '"' for line in lines[start:end]], 'setup chunk mismatch')
    mapping = guard['load_mapping']
    at = END - mapping['virtual_address']
    require(0 <= at and ENTER - mapping['virtual_address'] <= mapping['file_size'], 'bad load bounds')
    pos = mapping['file_offset'] + at
    image = binary[pos:pos + ENTER - END]
    groups, counts, steps = verify_lines(values, lines[start + 8:end], image)
    return {
        'scope': 'Finite setup artifact comparison, no claim of execution or ISA correspondence.',
        'full_port_complete': False, 'proof_acceptance': False,
        'elf_sha256': sha(binary), 'assembly_sha256': sha(asm), 'checker_table_sha256': sha(table),
        'setup_chunk_sha256': sha(chunk), 'extractor_sha256': sha(Path(__file__).read_bytes()),
        'file_offset': pos, 'first_store_group_va': END, 'tail_va': TAIL, 'decline_va': DECLINE,
        'enter_va': ENTER, 'store_bytes': TAIL - END, 'store_sha256': sha(image[:TAIL - END]),
        'tail_and_decline_sha256': sha(image[TAIL - END:]), 'rom_bytes': len(rom),
        'rom_sha256': sha(rom), 'groups': len(groups), 'families': dict(counts),
        'store_instructions': steps, 'register_stores': [row for row in groups if row[3] == 'register'],
        'group_fields': ['code_offset', 'length', 'destination_offset', 'family', 'value'],
        'groups_sha256': sha(json.dumps(groups, separators=(',', ':')).encode('ascii')),
        'relocations_inspected': guard['dynamic_relocations_inspected'], 'relocations_in_range': 0,
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--elf', type=Path, required=True)
    parser.add_argument('--assembly', type=Path, required=True)
    parser.add_argument('--generated', type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(check(args.elf, args.assembly, args.generated), indent=2))
