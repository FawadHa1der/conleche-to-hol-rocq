#!/usr/bin/env python3
"""Check every directive of the pinned checker.s against the validated PIE.

GNU objdump supplies instruction boundaries and AT&T operands. Match its
bytes to the actual executable mapping and decode signed direct transfers
again from those bytes. No execution of the checker and no proof credit.

--output writes the tables to a new directory. k is the zero-based index
in X64Parse.code including labels. Offset k is relative to TEXT, preceding
the directive. The last offset is the end sentinel. Lines are one-based.
"""
import argparse
from collections import Counter
from io import BytesIO
import json
from pathlib import Path
import re
import struct
import subprocess

from inspect_x64_decline_image import ASM_SHA, ELF_SHA, inspect, require, sha


ASSEMBLY = Path(__file__).resolve().parents[2] / 'con-agua-hol-light/artifact/checker.s'
OBJDUMP = Path('/usr/bin/objdump')
TEXT, END = 0x16E53C, 0x282DD2
DATA, DATA_END = 0x163364, 0x16CA06
TEXT_SHA = 'fe151bd90feb8d4e914f317a2109a4ec4f42ae11852e66603c6796a8f2447921'
DATA_SHA = '78291c70de1c74d09d84dce7611ea57e793954b6d7ca19d130518105614f7e57'
TABLE_SHA = {
    'text.bin': TEXT_SHA,
    'rodata.bin': DATA_SHA,
    'instructions.tsv': 'b63eb73298fcda83e0599d1498bfacd35ae0c763f06a741e9238f9194594a108',
    'labels.tsv': '4f29f9b8854db8f7de8cdf724610bf77b999bd3f79f0cdfa083062e762e67f9d',
    'offsets.u32le': '8141dd4115ab8fcda6253e06b2d5d54a4fbcb49979efe58eec187529a8cc1292',
    'rodata.tsv': 'c8218b1a15aaa7f855a5a105a9bd8e9b59e011e9ea98d8b0e3319f0fbed289a1',
    'transfers.tsv': '8aed4f21becfc31c1b2237fffec49a3fd04d9de654591d6c9172029fce2c6d78',
    'widths.u8': '5b5e40a6f1bb65bc310523c53e37dfccb51ad43c77447e32fece0b5ebbc7adf3',
}
TEXT_START_LINE, DATA_LINE = 8, 226199
PREAMBLE = ['.text', '.globl ca_start', '.globl ca_start_a', '.globl ca_check_b',
            '.globl ca_check_seq', '.text', '.globl ca_enter']
LABEL = re.compile(r'(?:\.L)?ca_[a-zA-Z0-9_]+')
DECIMAL = re.compile(r'0|-?[1-9][0-9]*')
MEMORY = re.compile(r'(-?[0-9]+)?\((%\w+)(?:,(%\w+),([148]))?\)')
REG64 = set('%rax %rbx %rcx %rdx %rsi %rdi %rsp %rbp'.split()) | {f'%r{i}' for i in range(8, 16)}
REG32 = set('%eax %ebx %ecx %edx %esi %edi %esp %ebp'.split()) | {f'%r{i}d' for i in range(8, 16)}
# Source forms actually occurring in this image. r is a 64-bit register,
# d a 32-bit register, c %cl, i an immediate, m a memory reference.
FORMS = {
    **dict.fromkeys(('movq', 'addq', 'cmpq', 'subq', 'orq'), ('im', 'ir', 'mr', 'rm', 'rr')),
    **dict.fromkeys(('andq', 'imulq'), ('ir', 'mr', 'rr')),
    **dict.fromkeys(('cmova', 'cmovb', 'cmovbe', 'cmove', 'cmovne'), ('rr',)),
    **dict.fromkeys(('mulq', 'pushq', 'popq'), ('r',)),
    'xorq': ('mr', 'rr'), 'movl': ('md', 'dm'), 'lea': ('mr',), 'movzbq': ('mr',),
    'shlq': ('cr', 'ir'), 'shrq': ('cr', 'ir'), 'ret': ('',),
}
# Opcode bytes followed by a signed, little-endian rel8 or rel32.
TRANSFERS = {b'\xe8': ('call', 4), b'\xe9': ('jmp', 4), b'\xeb': ('jmp', 1)}
for condition, branch in [(2, 'jb'), (3, 'jae'), (4, 'je'), (5, 'jne'),
                          (6, 'jbe'), (7, 'ja'), (12, 'jl')]:
    TRANSFERS[bytes([0x70 + condition])] = (branch, 1)
    TRANSFERS[bytes([0x0f, 0x80 + condition])] = (branch, 4)
BRANCHES = {kind for kind, _ in TRANSFERS.values()}


def integer(s, bits=64):
    require(DECIMAL.fullmatch(s), 'invalid decimal ' + s)
    n = int(s)
    require(-(1 << (bits - 1)) <= n < 1 << (bits - 1), 'integer out of range')
    return n


def operand(s):
    if s in REG64:
        return 'r', s
    if s in REG32:
        return 'd', s
    if s == '%cl':
        return 'c', s
    if s.startswith('$'):
        return 'i', integer(s[1:])
    match = MEMORY.fullmatch(s)
    require(match, 'unsupported operand ' + s)
    disp, base, index, scale = match.groups()
    require(base in REG64 and (not index or (index in REG64 and index != '%rsp')), 'invalid address')
    n = integer(disp, 32) if disp else 0
    # rbp/r13 encode a zero displacement explicitly even when omitted.
    prefix = hex(n) if n or base in ('%rbp', '%r13') else ''
    return 'm', prefix + '(' + base + (',' + index + ',' + scale if index else '') + ')'


def att(mnemonic, args):
    """Render exactly the disassembler's suffix, width and operand conventions."""
    require(mnemonic in FORMS, 'unsupported instruction ' + mnemonic)
    params = [operand(s) for s in args.split(', ')] if args else []
    form = ''.join(kind for kind, _ in params)
    require(form in FORMS[mnemonic], 'unsupported operand form ' + mnemonic + ' ' + form)
    operands = [value for _, value in params]
    name = mnemonic + 'q' if mnemonic.startswith('cmov') or mnemonic in ('ret', 'lea') else mnemonic
    if form.startswith('i'):
        n = operands[0]
        if mnemonic in ('shlq', 'shrq'):
            require(0 <= n <= 63, 'unsupported shift count')
        if not -(1 << 31) <= n < 1 << 31:
            require(mnemonic == 'movq' and form == 'ir', 'unsupported wide immediate')
            name = 'movabsq'
        operands[0] = '$1' if n == 1 and mnemonic in ('shlq', 'shrq') else '$' + hex(n % (1 << 64))
        if mnemonic == 'imulq':
            operands.append(operands[1])
    return [name, ','.join(operands)] if operands else [name]


def transfer(mnemonic, args, address, raw, disassembled, symbols):
    require(LABEL.fullmatch(args), 'unsupported transfer destination')
    prefix = raw[:2] if raw.startswith(b'\x0f') else raw[:1]
    require(prefix in TRANSFERS, 'unknown transfer opcode')
    kind, size = TRANSFERS[prefix]
    require(kind == mnemonic and len(raw) == len(prefix) + size, 'wrong transfer opcode or width')
    disp = int.from_bytes(raw[len(prefix):], 'little', signed=True)
    target = address + len(raw) + disp
    name = mnemonic + 'q' if prefix in (b'\xe8', b'\xe9') else mnemonic
    require(len(disassembled) == 3 and disassembled[:2] == [name, f'{target:x}'],
            'disassembly disagrees with signed displacement')
    desc = re.fullmatch(r'<(ca_\w+)(?:\+0x([0-9a-f]+))?>', disassembled[2])
    require(desc and desc[1] in symbols and symbols[desc[1]] + int(desc[2] or '0', 16) == target,
            'invalid disassembled symbol annotation')
    return disp, target


def disassemble(elf, symbols):
    """Reject skipped ranges, unaccounted symbol headers and wrapped byte rows."""
    args = [str(OBJDUMP), '-d', '-M', 'suffix', '--insn-width=16',
            f'--start-address={TEXT:#x}', f'--stop-address={END:#x}', str(elf)]
    result = subprocess.run(args, capture_output=True, check=True, env={'LC_ALL': 'C'})
    require(not result.stderr, 'unexpected objdump diagnostic')
    lines = iter(filter(None, result.stdout.decode('ascii').splitlines()))
    require(next(lines, '') == f'{elf}:     file format elf64-x86-64'
            and next(lines, '') == 'Disassembly of section .text:', 'wrong objdump header')
    seen = {}
    bound = TEXT
    for line in lines:
        if not line.startswith(' '):
            label = re.fullmatch(r'([0-9a-f]{16}) <(ca_\w+)>:', line)
            require(label and int(label[1], 16) == bound and label[2] not in seen,
                    'unexpected disassembly label or gap')
            seen[label[2]] = bound
            continue
        row = re.fullmatch(r' +([0-9a-f]+):\t((?:[0-9a-f]{2} ){1,15}) *\t(\S.*)', line)
        require(row and int(row[1], 16) == bound, 'malformed or discontinuous disassembly')
        raw = bytes.fromhex(row[2])
        yield bound, raw, row[3].split()
        bound += len(raw)
    require(bound == END and seen == symbols, 'incomplete disassembly or symbol table')


def row(table, *fields):
    table.write(('\t'.join(map(str, fields)) + '\n').encode('ascii'))


def layout(lines, image, instructions, symbols):
    """Advance over label aliases without consuming bytes or instructions."""
    ins, labs, edges = BytesIO(), BytesIO(), BytesIO()
    row(ins, 'k', 'line', 'instruction', 'offset', 'next_offset', 'bytes_hex', 'assembly')
    row(labs, 'k', 'line', 'instruction', 'offset', 'label')
    row(edges, 'k', 'offset', 'kind', 'label', 'displacement', 'label_k', 'instruction_k', 'target_offset')
    widths, offsets = bytearray(), bytearray()
    hist, counts = Counter(), Counter()
    pending, labels, external, starts = [], {}, {}, {}
    cursor = index = wide_negative = 0
    for k, source in enumerate(lines):
        number = k + TEXT_START_LINE
        offsets.extend(struct.pack('<I', cursor))
        if source.endswith(':'):
            name = source[:-1]
            require(LABEL.fullmatch(name) and name not in labels, f'bad or duplicate label at {number}')
            labels[name] = (k, cursor)
            if not name.startswith('.L'):
                external[name] = TEXT + cursor
            row(labs, k, number, index, cursor, name)
            widths.append(0)
            continue
        current = next(instructions, None)
        require(current is not None, f'missing instruction for line {number}')
        address, raw, op = current
        after = cursor + len(raw)
        require(address == TEXT + cursor and 1 <= len(raw) <= 15 and image[cursor:after] == raw,
                f'wrong bytes or instruction address at line {number}')
        mnemonic, sep, args = source.partition(' ')
        require(bool(args) == bool(sep), f'empty trailing operand at {number}')
        if mnemonic in BRANCHES:
            disp, target = transfer(mnemonic, args, address, raw, op, symbols)
            pending.append((k, cursor, mnemonic, args, disp, target - TEXT))
        else:
            require(att(mnemonic, args) == op, f'wrong mnemonic or operands at line {number}: {source}')
            wide_negative += op[0] == 'movabsq' and args.startswith('$-')
        row(ins, k, number, index, cursor, after, raw.hex(), source)
        starts[cursor] = k
        widths.append(len(raw))
        hist[len(raw)] += 1
        counts[mnemonic] += 1
        cursor = after
        index += 1
    require(next(instructions, None) is None and cursor == len(image), 'unaccounted code or instructions')
    require(external == symbols, 'source labels disagree with ELF')
    require(all(at in starts for _, at in labels.values()), 'label without instruction')
    offsets.extend(struct.pack('<I', cursor))
    for k, offset, kind, name, displacement, dest in pending:
        require(name in labels and labels[name][1] == dest and dest in starts,
                f'target mismatch at line {k + TEXT_START_LINE}')
        row(edges, k, offset, kind, name, displacement, labels[name][0], starts[dest], dest)
    addresses = {at for _, at in labels.values()}
    report = dict(directives=len(lines), instructions=index, labels=len(labels),
                  distinct_label_addresses=len(addresses), alias_labels=len(labels) - len(addresses),
                  text_symbols=len(symbols), transfers=len(pending),
                  distinct_target_labels=len({p[3] for p in pending}),
                  distinct_target_addresses=len({p[5] for p in pending}),
                  wide_negative_immediates=wide_negative,
                  widths={str(w): n for w, n in sorted(hist.items())},
                  instructions_over_ten_bytes=sum(n for w, n in hist.items() if w > 10),
                  mnemonics=dict(sorted(counts.items())))
    return report, {'instructions.tsv': ins.getvalue(), 'labels.tsv': labs.getvalue(),
                    'transfers.tsv': edges.getvalue(), 'widths.u8': bytes(widths),
                    'offsets.u32le': bytes(offsets), 'text.bin': image}


def read_data(lines, image):
    table = BytesIO()
    row(table, 'line', 'label', 'virtual_address', 'bytes', 'sha256')
    names, declared = {}, set()
    at = 0
    section = None
    for line, text in enumerate(lines, DATA_LINE):
        if text in ('.section .rodata', '.section .note.GNU-stack,"",@progbits'):
            section = text
            continue
        require(section == '.section .rodata', 'unexpected non-data directive')
        if text.startswith('.globl '):
            name = text[7:]
            require(LABEL.fullmatch(name) and name not in declared, 'bad data symbol declaration')
            declared.add(name)
            continue
        match = re.fullmatch(r'(ca_\w+): \.(quad|byte) (.+)', text)
        require(match and match[1] in declared and match[1] not in names, f'bad data line {line}')
        name, kind, data = match.groups()
        if kind == 'quad':
            raw = struct.pack('<q', integer(data))
        else:
            raw = bytes(integer(s) for s in data.split(', '))
        require(image[at:at + len(raw)] == raw, 'wrong ELF data for ' + name)
        names[name] = DATA + at
        row(table, line, name, DATA + at, len(raw), sha(raw))
        at += len(raw)
    require(at == len(image) and set(names) == declared, 'incomplete data section')
    return names, table.getvalue()


def elf_tables(binary, info):
    """inspect() already pins the whole ELF and checks table bounds and strides."""
    phoff, shoff = struct.unpack_from('<QQ', binary, 32)
    phnum, _, shnum = struct.unpack_from('<HHH', binary, 56)
    programs = [struct.unpack_from('<IIQQQQQQ', binary, phoff + i * 56) for i in range(phnum)]
    sections = [struct.unpack_from('<IIQQQQIIQQ', binary, shoff + i * 64) for i in range(shnum)]

    def segment(lo, hi, section, flags, offset, digest):
        loads = [p for p in programs if p[0] == 1 and p[3] < hi and lo < p[3] + p[6]]
        require(len(loads) == 1, 'missing or overlapping load segment')
        p, s = loads[0], sections[section]
        require(p[1] == flags and p[3] <= lo and hi <= p[3] + p[5]
                and p[2] + lo - p[3] == offset, 'wrong load permissions or mapping')
        require(s[1] == 1 and s[2] & 7 == (6 if flags == 5 else 2)
                and s[3] <= lo and hi <= s[3] + s[5] and s[4] + lo - s[3] == offset,
                'image outside expected ELF section')
        data = binary[offset:offset + hi - lo]
        require(sha(data) == digest, 'changed mapped bytes')
        return data

    code = segment(TEXT, END, 13, 5, 0x16D53C, TEXT_SHA)
    data = segment(DATA, DATA_END, 10, 4, DATA, DATA_SHA)
    public = {line[7:] for line in PREAMBLE if line.startswith('.globl ')}
    text_names, data_names = {}, {}
    count = 0
    for section in sections:
        kind, start, length, stride = section[1], section[4], section[5], section[9]
        require(kind != 19, 'unsupported RELR relocations')
        if kind in (4, 9):
            for pos in range(start, start + length, stride):
                address, relocation = struct.unpack_from('<QQ', binary, pos)
                require(relocation & 0xffffffff in (6, 7, 8), 'unsupported relocation width')
                require((address + 8 <= TEXT or END <= address)
                        and (address + 8 <= DATA or DATA_END <= address), 'overlapping relocation')
                count += 1
        if kind in (2, 11):
            strings = sections[section[6]]
            names = binary[strings[4]:strings[4] + strings[5]]
            for pos in range(start, start + length, stride):
                n, binding, other, idx, value, size = struct.unpack_from('<IBBHQQ', binary, pos)
                name = names[n:names.index(0, n)].decode('ascii')
                in_text, in_data = TEXT <= value < END, DATA <= value < DATA_END
                if not (in_text or in_data or name.startswith('ca_')):
                    continue
                require((in_text or in_data) and name.startswith('ca_') and name not in text_names
                        and name not in data_names and other == size == 0, 'bad checker symbol')
                require(idx == (13 if in_text else 10)
                        and binding == (16 if in_data or name in public else 0),
                        'wrong symbol section or binding for ' + name)
                (text_names if in_text else data_names)[name] = value
    require(count == info['dynamic_relocations_inspected'], 'relocation census mismatch')
    require(public <= text_names.keys(), 'missing global code symbol')
    return code, data, text_names, data_names


def check(elf, assembly=ASSEMBLY, output=None):
    elf = elf.resolve(strict=True)
    binary, source = elf.read_bytes(), assembly.read_bytes()
    _, _, info = inspect(binary, source)
    code, data, text_names, data_names = elf_tables(binary, info)
    lines = source.decode('ascii').splitlines()
    require(lines[:TEXT_START_LINE - 1] == PREAMBLE and len(lines) == 226227, 'bad source framing')
    names, table = read_data(lines[DATA_LINE - 1:], data)
    require(names == data_names and len(names) == 12, 'wrong ELF data declarations')
    tool = sha(OBJDUMP.read_bytes())
    stats, tables = layout(lines[TEXT_START_LINE - 1:DATA_LINE - 1], code,
                           disassemble(elf, text_names), text_names)
    require(sha(OBJDUMP.read_bytes()) == tool and sha(elf.read_bytes()) == ELF_SHA,
            'changed objdump or executable during inspection')
    tables.update({'rodata.tsv': table, 'rodata.bin': data})
    hashes = {name: sha(blob) for name, blob in tables.items()}
    require(hashes == TABLE_SHA, 'layout table digest changed')
    report = dict(status='external_layout_inspection_only', assembly_sha256=ASM_SHA,
                  elf_sha256=ELF_SHA, objdump_sha256=tool, extractor_sha256=sha(Path(__file__).read_bytes()),
                  text_virtual_address=TEXT, text_file_offset=0x16D53C, text_bytes=len(code),
                  rodata_virtual_address=DATA, rodata_file_offset=DATA, rodata_bytes=len(data),
                  rodata_symbols=len(names), dynamic_relocations_inspected=info['dynamic_relocations_inspected'],
                  overlapping_relocations=0, tables_sha256=hashes, **stats,
                  layout_encoding='k counts instructions and labels from zero. widths.u8[k] is zero for labels. '
                                  'offsets.u32le[k] is relative to text_virtual_address, including an end sentinel.',
                  proof_acceptance=False, full_port_complete=False,
                  trust_boundary='External ELF inspection and GNU objdump. Rocq parsing, decoding and Host laws require kernel proofs.')
    if output is not None:
        output.mkdir(parents=True, exist_ok=False)
        for name, blob in tables.items():
            with (output / name).open('xb') as stream:
                stream.write(blob)
        with (output / 'receipt.json').open('x') as stream:
            json.dump(report, stream, sort_keys=True, indent=2)
            stream.write('\n')
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--elf', type=Path, required=True)
    parser.add_argument('--assembly', type=Path, default=ASSEMBLY)
    parser.add_argument('--output', type=Path, help='new directory for the layout tables and receipt')
    args = parser.parse_args()
    print(json.dumps(check(args.elf, args.assembly, args.output), indent=2, sort_keys=True))
