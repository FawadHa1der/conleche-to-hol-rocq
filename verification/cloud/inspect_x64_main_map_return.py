"""Inspect the pinned main path from the first mmap return PC to close or fallback."""
from argparse import ArgumentParser
import json
from pathlib import Path
from struct import unpack

from inspect_x64_main_setup import ELF_SHA, instructions, literal, meta, one, require, sha

FILE = 'X64MainMapReturn.v'
PARTS = ('cmpFailed', 'jumpFailed', 'saveMapping', 'copyDescriptor', '(B 232 :: closeDisp)')


def inspect(elf, decoded, src):
    loads = meta.check_header(elf[:680])

    def read(va, n, flags=4):
        pos = meta.file_offset(loads, va, n, flags)
        return elf[pos:pos+n]

    def target(a, bs, width=4):
        return a + len(bs) + int.from_bytes(bs[-width:], 'little', signed=True)

    parts = one(r'Definition closeText := ([\s\w+():]+)\.', src)
    require(tuple(x.strip() for x in parts.split('++')) == PARTS, 'close order')
    code = [literal(src, name) for name in PARTS[:-1]] + [b'\xe8'+literal(src, 'closeDisp')]
    require(code == [bs for a, (bs, _) in decoded.items() if 1498470 <= a < 1498486],
            'close disassembly')
    require(meta.file_offset(loads, 1498470, 16, 5) == 1494374 and
            read(1498470, 16, 5) == b''.join(code), 'close instruction bytes')
    require([bs.hex() for bs in code] ==
            ['4883f8ff', '7416', '4989c7', '89ef', 'e81a511100'], 'close registers or widths')
    require(read(1498465, 5, 5) == b'\xe8\x1a\x51\x11\x00' and
            target(1498465, read(1498465, 5, 5)) == 2633344, 'mmap call site')
    require(read(1498442, 2, 5) == b'\x75\x36' and
            target(1498442, read(1498442, 2, 5), 1) == target(1498474, code[1], 1) == 1498498
            and read(1498498, 3, 5).hex() == '4c89e3', 'shared fallback')
    require(target(1498481, code[-1]) == 2633360 and '<close@plt>' in decoded[1498481][1],
            'close call')
    # These next two instructions have not been included in the Rocq theorem.
    mark = read(1498486, 7, 5)
    branch = read(1498493, 5, 5)
    require(mark[:2] == b'\xc6\x05' and mark[-1] == 1 and
            1498493 + int.from_bytes(mark[2:-1], 'little', signed=True) == 2642648 and
            '<in_mapped>' in decoded[1498486][1], 'close return PC')
    require(branch[:1] == b'\xe9' and target(1498493, branch) == 1498697, 'region jump')
    jump = read(2633360, 6, 5)
    require(jump[:2] == b'\xff\x25' and target(2633360, jump) == 2642424, 'close GOT')
    tags = meta.check_dynamic(read(0x283fc0, 416, 6))
    meta.check_relas(read(tags[7], tags[8]+tags[2]), tags, loads)
    require(unpack('<QQq', read(tags[23]+24*8, 24)) == (2642424, (11 << 32) + 7, 0),
            'close JUMP_SLOT')
    ident, info, other, section, value, count = unpack('<IBBHQQ', read(tags[6]+24*11, 24))
    require((info, other, section, value, count) == (18, 0, 0, 0, 0) and
            read(tags[5]+ident, 6) == b'close\0', 'close import')
    require(read(tags[0x6ffffff0]+2*11, 2) == b'\x03\x00' and
            unpack('<IHHII', read(tags[0x6ffffffe]+16, 16)) == (0x09691a75, 0, 3, 300, 16)
            and read(tags[5]+300, 12) == b'GLIBC_2.2.5\0', 'close version')
    claims = (
        'FileAt f 1494374 closeText', 'BytesAt m (site b 1498470) closeText',
        'compared d RAX (-1)', 'if X64Words.eqb (regs d RAX) (W (-1)) then 1498498 else 1498476',
        'setReg d R15 (regs d RAX)', 'setReg d RDI (W (low d RBP))',
        'direct_call b 1498481 1498486 2633360 1134874',
        r'FstatFrame b sp sent stop p /\ regs stop R14 = regs sent R14',
        'MapRequest f b sp jobs path desc size sent -> MapFrame b sp sent stop p',
        'regs stop RAX = W (-1) ->', 'regs stop RAX <> W (-1) ->',
        'drive mapExecute 3 (State stop p) bits', 'drive mapExecute 6 (State stop p) bits',
        'Some (State out (site b 1498498),bits)', 'Fallback f b sp jobs path desc (dmem stop) out',
        'Some (State out (site b 2633360),bits)',
        'CloseRequest f b sp jobs desc size (regs stop RAX) out',
        r'regs out RDI = W (lo32 (U desc)) /\ regs out R14 = size /\ regs out R15 = ptr',
        'load 8 (dmem out) (regs out RSP) = Some (U (site b 1498486))',
        'load 8 (dmem out) (address (sp+40)) = Some (U jobs)',
        'store 8 (dmem stop) (address sp) (U (site b 1498486))',
    )
    for key in claims:
        require(key in src, 'Rocq statement ' + key)
    require(sha(elf) == ELF_SHA, 'unexpected ELF')
    return dict(scope='static mmap result to fallback or close call', elf_sha256=sha(elf),
                instructions=5, code_bytes=16, rva=1498470, file_offset=1494374,
                fallback=1498498, close_plt=2633360, close_slot=2642424, close_return=1498486,
                inspected_only={'in_mapped': 2642648, 'region_jump': 1498697},
                source_sha256={FILE: sha(src.encode())},
                proof_acceptance=False, full_port_complete=False)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--elf', required=True, type=Path)
    parser.add_argument('--source', default=meta.SOURCE.parent, type=Path)
    args = parser.parse_args()
    image = args.elf.read_bytes()
    require(sha(image) == ELF_SHA, 'unexpected ELF')
    print(json.dumps(inspect(image, instructions(args.elf), (args.source / FILE).read_text(encoding='ascii')),
                     indent=2, sort_keys=True))
