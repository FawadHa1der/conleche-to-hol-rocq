"""Compare every post-JE Rocq instruction, main.c string, signed reason and output PLT."""
from argparse import ArgumentParser
import json
from pathlib import Path
from struct import iter_unpack, unpack_from

from checker_verdict_data import REASONS, read_pinned, tags
from inspect_x64_main_tail import literal, meta, one, require, sha

START = 1499827
END = 1500034
FORMATS = {
    10639: b'accept', 11070: b'exhausted', 4713: b'ok %llu\n',
    4051: b'rejected%s%s\n', 10259: b'declined%s%s\n', 4241: b'error%s%s\n',
    4286: b'', 11080: b': ', 8473: b'unknown reason',
}
TARGETS = {2633456: 'printf', 2633632: 'puts'}


def inspect(binary, loads, source, reasons):
    def read(va, size, flags=4):
        offset = meta.file_offset(loads, va, size, flags)
        return binary[offset:offset+size]

    start = meta.file_offset(loads, START, END-START, 5)
    require(start == 1495731, 'post-JE position')
    ordered = one(r'Definition outputText :=([\s\w+]+)\.', source)
    names = [n.strip() for n in ordered.split('++')]
    require(len(names) == len(set(names)) == 55, 'instruction count')
    entries = []
    for name in names:
        address = int(one(r'Lemma at_' + name + r' m b : Loaded m b -> BytesAt m '
                          r'\(site b (\d+)\) ' + name + r'\.', source))
        data = literal(source, name)
        require(data == read(address, len(data), 5), 'instruction mismatch ' + name)
        entries.append((address, name, data))
    raw = b''.join(data for _, _, data in entries)
    require(raw == read(START, END-START, 5), 'outputText sequence')
    starts = {a for a, _, _ in entries}
    mapped = set()
    calls = {}
    pc = START
    for a, name, data in entries:
        require(a == pc, 'instruction placement')
        pc += len(data)
        if data.startswith(b'\x48\x8d'):
            require(data[2] & 0xc7 == 5, 'RIP LEA addressing')
            mapped.add(pc + int.from_bytes(data[-4:], 'little', signed=True))
        if data[0] == 232:
            dest = pc + int.from_bytes(data[1:], 'little', signed=True)
            expected = 'puts' if name in {'callAccept', 'callResource'} else 'printf'
            require(TARGETS.get(dest) == expected, 'output CALL destination')
            calls[name] = dict(pc=a, target=dest, return_pc=pc, symbol=expected)
        if data[0] in (116, 117, 119, 233, 235):
            dest = pc + int.from_bytes(data[1:], 'little', signed=True)
            require(dest in starts, 'branch to non-instruction')
    require(pc == END and len(calls) == 6 and mapped == set(FORMATS) | {1454308},
            'post-JE coverage')
    for addr, msg in FORMATS.items():
        require(read(addr, len(msg)+1) == msg + b'\0', 'format or separator ' + str(addr))
    table = read(1454308, 640)
    msgs = [b''] + [row.split('\t')[2].encode() for row in reasons.splitlines()
                    if row.strip() and not row.startswith('#')]
    require(len(msgs) == len(tags(reasons)) == 160, 'reason count')
    for i, ((delta,), msg) in enumerate(zip(iter_unpack('<i', table), msgs, strict=True)):
        addr = 1454308 + delta
        require(0 <= addr and addr + len(msg) < 12400 and
                read(addr, len(msg)+1) == msg + b'\0', 'reason offset or text ' + str(i))

    dyn = meta.check_dynamic(read(0x283fc0, 416, 6))
    require((dyn[5], dyn[10]) == (0x664,345), 'string table')
    slots = {}
    relocs = list(iter_unpack('<QQq', read(dyn[23], dyn[2])))
    for address, name in TARGETS.items():
        jump = read(address, 6, 5)
        require(jump[:2] == b'\xff\x25', 'PLT indirect JMP')
        slot = address + 6 + int.from_bytes(jump[2:], 'little', signed=True)
        matches = [info >> 32 for target, info, addend in relocs
                   if target == slot and (info & 0xffffffff) == 7 and addend == 0]
        require(len(matches) == 1, 'PLT relocation')
        ident = matches[0]
        require(0 < ident < (dyn[0x6ffffff0] - dyn[6]) // dyn[11], 'symbol index')
        off = unpack_from('<I', read(dyn[6] + dyn[11] * ident, dyn[11]))[0]
        require(off + len(name) < dyn[10] and
                read(dyn[5]+off, len(name)+1) == name.encode() + b'\0', 'output symbol')
        slots[name] = dict(plt=address, slot=slot, symbol_index=ident)
    return dict(scope='post_je_output_inspection', elf_sha256=sha(binary),
                rocq_sha256=sha(source.encode()), output_sha256=sha(raw),
                table_sha256=sha(table), post_je_file_offset=start, instruction_count=len(names),
                post_je_bytes=len(raw), reason_count=len(msgs), output_calls=calls,
                linkage=slots, proof_acceptance=False, full_port_complete=False)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--elf', type=Path, required=True)
    p.add_argument('--source', type=Path, default=meta.SOURCE.with_name('X64OutputBytes.v'))
    p.add_argument('--con-agua', type=Path, default=Path('/workspace/upstream-con-agua'))
    opts = p.parse_args()
    elf = opts.elf.read_bytes()
    loads = meta.check_header(meta.extract(elf)['header'])
    print(json.dumps(inspect(elf, loads, opts.source.read_text(encoding='ascii'),
        read_pinned(opts.con_agua, REASONS)), sort_keys=True, indent=2))
