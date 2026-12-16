"""Verify the literal hint block and compare its aligned ranges against main.c."""
from argparse import ArgumentParser
import json
from pathlib import Path

from inspect_x64_main_setup import (
    ASM_SHA, CONSTANTS, ELF_SHA, MAIN_SHA, instructions, literal, meta, one, require, sha,
)

BLOCK = ('moveLo', 'maskLo', 'moveHi', 'maskHi', 'endBack', 'distance', 'emptySpan',
         'advice', '(B 232 :: adviseDisp)', 'resume')
HUGE = 1 << 21
U64 = (1 << 64) - 1


def inspect(elf, source, decoded):
    """Use the objdump output for boundaries and direct wire bytes for all immediate fields."""
    loads = meta.check_header(elf[:680])
    pos = meta.file_offset(loads, 1498827, 44, 5)
    require(pos == 1494731, 'mapping')
    order = one(r'Definition hintText := ([\s\w+():]+)\.', source)
    require(tuple(' '.join(a.split()) for a in order.split('++')) == BLOCK, 'order')
    code = [literal(source, a) for a in BLOCK[:8]]
    code.extend([b'\xe8' + literal(source, 'adviseDisp'), literal(source, 'resume')])
    actual = [raw for a, (raw, _) in decoded.items() if 1498827 <= a < 1498871]
    require(code == actual and b''.join(code) == elf[pos:pos+44], 'hint bytes')
    require(code[0].hex() == '4889df' and code[2].hex() == '4c89ee', 'register moves')
    for op, i in [('4881e7', 1), ('4881e6', 3), ('4881c6', 4)]:
        require(code[i][:3].hex() == op and
                int.from_bytes(code[i][3:], 'little', signed=True) == -HUGE, op)
    require(code[5].hex() == '4829fe' and code[6].hex() == '76d5', 'unsigned skip')
    require(code[7].hex() == 'ba0e000000', 'MADV_HUGEPAGE')
    require(1498869 + int.from_bytes(code[8][1:], 'little', signed=True) == 2633440,
            'madvise destination')
    require(code[9].hex() == 'ebc9' and
            1498871 + int.from_bytes(code[9][1:], 'little', signed=True) == 1498816, 'resume')
    for piece in ('HintAt m b := BytesAt m (site b 1498827) hintText.',
                  'FileAt f 1494731 hintText', 'Z.land (U x) (U (W (-2097152)))',
                  'add (W (-2097152)) (page (regs d R13))',
                  'sub (hi d) (lo d)', 'U (hi d) <=? U (lo d) then 1498816 else 1498859',
                  'callState (hintArgs d bits) (site b 1498869)',
                  'regs out RDI = lo d /\\ regs out RSI = span d /\\ regs out RDX = W 14',
                  'site b 2633440', 'skip (skip bits)'):
        require(piece in source, 'Rocq statement ' + piece)
    sizes = {}
    for name, (_, addr, expected) in CONSTANTS.items():
        p = meta.file_offset(loads, addr, 8, 4)
        sizes[name] = int.from_bytes(elf[p:p+8], 'little')
        require(sizes[name] == expected, name)
    require(sha(elf) == ELF_SHA, 'ELF digest')
    # Exercise the C unsigned formulas and the instruction formulas independently.
    tests = 0
    for region in (0, 1, HUGE-1, 0x400000, 0x40000000, U64-HUGE, U64):
        for i in range(sizes['ca_nw']):
            slot = sizes['ca_slot']
            start = (region + sizes['ca_w0'] + slot*i) & U64
            lo = (start + HUGE + HUGE - 1) & (U64 - HUGE + 1)
            hi = (start + slot - HUGE) & (U64 - HUGE + 1)
            rbx = (start + 0x3fffff) & U64
            r13 = (start + slot) & U64
            rdi = rbx & -HUGE
            rsi = ((r13 & -HUGE) - HUGE) & U64
            require((rdi, rsi) == (lo, hi), 'aligned interval')
            require((rsi < rdi or rsi == rdi) == (hi <= lo), 'JBE')
            tests += 1
    return dict(scope='static_main_advise_range', elf_sha256=sha(elf),
                source_sha256=sha(source.encode()), code_sha256=sha(elf[pos:pos+44]),
                rva=1498827, length=44, instructions=10, sampled_ranges=tests,
                proof_acceptance=False, full_port_complete=False)


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--elf', required=True, type=Path)
    ap.add_argument('--source', type=Path, default=meta.SOURCE.with_name('X64MainAdvise.v'))
    ap.add_argument('--upstream', type=Path, default=Path('/workspace/upstream-con-agua'))
    a = ap.parse_args()
    image = a.elf.read_bytes()
    require(sha(image) == ELF_SHA, 'input image')
    require(sha((a.upstream/'main.c').read_bytes()) == MAIN_SHA, 'input main.c')
    require(sha((a.upstream/'checker.s').read_bytes()) == ASM_SHA, 'input checker.s')
    print(json.dumps(inspect(image, a.source.read_text('ascii'), instructions(a.elf)),
                     indent=2, sort_keys=True))
