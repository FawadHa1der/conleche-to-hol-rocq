"""Compare the two main-call slices, the status constants and all reason messages.

This is static evidence. No code from the inspected image runs here.
"""
import argparse
import json
from pathlib import Path
import re
from struct import iter_unpack

import checker_elf_metadata as meta
from checker_verdict_data import REASONS, read_pinned, tags
from inspect_x64_decline_image import require, sha

PIN_SHA = '31a0fc94735e4b03e64c895ff343960e20b6c80f09967b05c9745c796d771e9d'
MAIN_SHA = '5a2cf3d88c14d7f1e3053eb2b81263b41495c901b762564af752d1e083bddbbf'


def one(pattern, text):
    hits = re.findall(pattern, text)
    require(len(hits) == 1, 'missing or ambiguous literal ' + pattern)
    return hits[0]


def call_bytes(source):
    opcode = one(r'Definition mainCall := B (\d+) :: mainDisp\.', source)
    args = one(r'Definition mainDisp := \[B (\d+);B (\d+);B (\d+);B (\d+)\]\.', source)
    return bytes(map(int, (opcode, *args)))


def inspect(elf, loads, pins, reasons, main, source):
    def read(va, length, flags=5):
        pos = meta.file_offset(loads, va, length, flags)
        return elf[pos:pos+length]

    def relative(va, opcode):
        inst = read(va, len(opcode)+4)
        require(inst.startswith(opcode), 'instruction prefix at ' + hex(va))
        return va + len(inst) + int.from_bytes(inst[-4:], 'little', signed=True)

    require(sha(main) == MAIN_SHA, 'wrong main.c')
    accept = int(one(r'#define ACCEPT (0x[0-9a-fA-F]+)ull', main.decode()), 16)
    pins_va = relative(0x16defc, b'\x48\x8d\x15')
    count = read(0x16df03, 5)
    require(count[0] == 0xb9, 'pin length instruction')
    size = int.from_bytes(count[1:], 'little')
    require((pins_va, size) == (12400, 1441908) and sha(pins) == PIN_SHA, 'pin arguments')
    require(meta.file_offset(loads, pins_va, size, 4) == pins_va and
            read(pins_va, size, 4) == pins, 'embedded pin bytes')
    require(read(0x16df08, 4) == b'\x41\x83\xfd\x02' and
            relative(0x16df0c, b'\x0f\x8c') == 0x16df95, 'default path branch')
    require(read(0x16df95, 15).hex() == '4c89ff4c89f64c8b04244c8b4c2408', 'argument moves')
    call = int(one(r'Definition callPC bias := W \((\d+) \+ bias\)\.', source))
    target = relative(call, b'\xe8')
    ret = call + 5
    require(meta.file_offset(loads, call, 5, 5) == 1494948, 'CALL file offset')
    require(read(call, 5) == call_bytes(source), 'CALL literal')
    require(target == int(one(r'Definition startPC bias := W \((\d+) \+ bias\)\.', source))
            == 1675062, 'ca_start destination')
    require(ret == int(one(r'Definition returnPC bias := W \((\d+) \+ bias\)\.', source))
            == 1499049, 'return PC')
    require(read(ret, 6) == b'\x48\x89\xc7\x48\x89\xd6', 'RAX/RDX to RDI/RSI')
    require(relative(0x16dfc0, b'\xe9') == 0x16e2a0, 'tail jump to print_verdict')
    region = int.from_bytes(read(0x16c9be, 8, 4), 'little')
    require(region == 6253472382992, 'ca_region_size')
    require(read(0x16e2a1, 10) == b'\x48\xb8' + accept.to_bytes(8, 'little') and
            accept == 71757147230292, 'accept word')
    require(read(0x16e2f8, 12).hex() == '89f883e0034889f948c1e902', 'class/reason operations')
    msgs = [b''] + [line.split('\t')[2].encode() for line in reasons.splitlines()
                    if line.strip() and not line.startswith('#')]
    require(len(msgs) == len(tags(reasons)), 'reason rows')
    require(read(0x16e304, 7) == b'\x48\x81\xff' + (4*len(msgs)-1).to_bytes(4, 'little'),
            'maximum reason code')
    addr = relative(0x16e30d, b'\x48\x8d\x35')
    table = read(addr, 4*len(msgs), 4)
    for i, ((delta,), msg) in enumerate(zip(iter_unpack('<i', table), msgs, strict=True)):
        require(read(addr + delta, len(msg)+1, 4) == msg + b'\0', f'reason {i}')
    return dict(scope='static_elf_main_comparison', elf_sha256=sha(elf), main_c_sha256=sha(main),
                rocq_sha256=sha(source.encode()), pins_sha256=sha(pins), pin_file_offset=pins_va,
                pin_bytes=size, region_bytes=region, call_virtual_address=call, call_file_offset=1494948,
                call_bytes=read(call, 5).hex(), ca_start=target, return_pc=ret, accept_word=accept,
                reason_entries=len(msgs), reason_table_virtual_address=addr,
                proof_acceptance=False, full_port_complete=False)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--elf', type=Path, required=True)
    p.add_argument('--source', type=Path, required=True, help='X64ELFMainCall.v')
    p.add_argument('--con-agua', type=Path, default=Path('/workspace/upstream-con-agua'))
    a = p.parse_args()
    binary = a.elf.read_bytes()
    checked = meta.extract(binary)
    print(json.dumps(inspect(binary, meta.check_header(checked['header']),
                             (a.con_agua / 'pins.bin').read_bytes(), read_pinned(a.con_agua, REASONS),
                             (a.con_agua / 'main.c').read_bytes(), a.source.read_text(encoding='ascii')),
                     indent=2, sort_keys=True))
