"""Check the strtol result, both argc branches and the executable open request."""
from argparse import ArgumentParser
import json
from pathlib import Path
from struct import unpack

from inspect_x64_main_setup import ELF_SHA, instructions, literal, meta, one, require, sha

FILES = ('X64MainDec32.v', 'X64MainStrtol.v', 'X64MainOpen.v', 'X64MainStrtolReturn.v')
PARTS = ('saveJobs', 'testJobs', 'badJobs', 'advanceArg', 'decArgc', 'finalCount',
         'wrongCount', 'loadPath', 'passPath', 'readOnly', 'noVector', '(B 232 :: openDisp)')


def sources(folder):
    return {name: (folder / name).read_text(encoding='ascii') for name in FILES}


def inspect(elf, decoded, src):
    dec, branch, send, route = (src[name] for name in FILES)
    loads = meta.check_header(elf[:680])

    def read(va, n, flags=4):
        pos = meta.file_offset(loads, va, n, flags)
        return elf[pos:pos+n]

    def target(a, bs):
        return a + len(bs) + int.from_bytes(bs[-4:], 'little', signed=True)

    parts = one(r'Definition pathText := ([\s\w+():]+)\.', branch)
    require(tuple(x.strip() for x in parts.split('++')) == PARTS, 'path order')
    code = [literal(branch, n) for n in PARTS[:-1]] + [b'\xe8' + literal(branch, 'openDisp')]
    require(code == [bs for a, (bs, _) in decoded.items() if 1498336 <= a < 1498378],
            'path disassembly')
    require(meta.file_offset(loads, 1498336, 42, 5) == 1494240 and
            read(1498336, 42, 5) == b''.join(code), 'path instruction bytes')
    require([bs.hex() for bs in code[:-1]] ==
            ['4889c3', '85db', '0f8ee1040000', '4983c608', 'ffcd', '83fd02',
             '0f85cb020000', '4d8b6608', '4c89e7', '31f6', '31c0'],
            'registers, widths or immediates')
    require(target(1498331, read(1498331, 5, 5)) == 2633296 and
            '<__isoc23_strtol@plt>' in decoded[1498331][1], 'strtol PLT')
    require(read(1498315, 2, 5) == b'\x75\x24' and 1498317 + 36 == 1498353,
            'unmatched option join')
    require(target(1498341, code[2]) == 1499596 and
            read(1499596, 7, 5).hex() == '488b05b55f1100', 'JLE to jobs error')
    require(target(1498356, code[6]) == 1499077 and
            read(1499077, 7, 5).hex() == '488b05bc611100', 'JNE to usage')
    require(read(1498378, 2, 5) == b'\x85\xc0', 'open return PC')
    require(target(1498373, code[-1]) == 2633312 and '<open@plt>' in decoded[1498373][1],
            'open PLT')
    jump = read(2633312, 6, 5)
    require(jump[:2] == b'\xff\x25' and target(2633312, jump) == 2642400, 'open GOT')
    tags = meta.check_dynamic(read(0x283fc0, 416, 6))
    meta.check_relas(read(tags[7], tags[8]+tags[2]), tags, loads)
    require(unpack('<QQq', read(tags[23]+24*5, 24)) == (2642400, (8 << 32) + 7, 0),
            'open JUMP_SLOT')
    ident, info, other, section, value, size = unpack('<IBBHQQ', read(tags[6]+24*8, 24))
    require((info, other, section, value, size) == (18, 0, 0, 0, 0) and
            read(tags[5]+ident, 5) == b'open\0', 'open import')
    require(read(tags[0x6ffffff0]+2*8, 2) == b'\x03\x00' and
            unpack('<IHHII', read(tags[0x6ffffffe]+16, 16)) == (0x09691a75, 0, 3, 300, 16)
            and read(tags[5]+300, 12) == b'GLIBC_2.2.5\0', 'open version')

    claims = (
        (dec, ('if UB op =? 255', 'decodeRM 0 args', 'Some (RCX, Reg r, 1%nat)',
               'cmpFlags32 x 1', 'Flags (cf (status d)) (pf f) (af f) (zf f) (sf f) (ofl f)',
               'r (W (lo32 (x-1)))', 'match testExecute s with',
               'test CLE (status (tested32 d r af)) = (sign32 (low d r) <=? 0)')),
        (branch, ('FileAt f 1494240 pathText', 'BytesAt m (site b 1498336) pathText',
                  'jobCount d := sign32 (low d RAX)', 'if jobCount d <=? 0 then 1499596 else 1498347',
                  'if negb (low d RBP =? 2) then 1499077 else 1498362',
                  'drive argvExecute 2 (State d (site b 1498353)) bits',
                  'low (shifted d bits) RBP = low d RBP - 1',
                  'regs (shifted d bits) R14 = offset (regs d R14) 8')),
        (send, ('direct_call b 1498373 1498378 2633312 1134934',
                'drive argvExecute 5 (State d (site b 1498362)) bits',
                'Some (State out (site b 2633312),skip (skip bits))',
                r'regs out RDI = path /\ regs out RSI = W 0 /\ regs out RAX = W 0',
                r'regs out R12 = path /\ regs out RBX = jobs /\ regs out RSP = address sp',
                'store 8 (dmem d) (address sp) (U (site b 1498378))')),
        (route, ('RetFrame b sent stop p', 'regs stop RBP = regs sent RBP',
                 'regs stop R14 = regs sent R14', 'popped f b sent stop p (site b 1498336)',
                 'actual <> needed', 'actual = needed', 'forall path, load 8 m ptr = Some (U path)',
                 'Route f b sp (W 0) (dmem stop) (offset (regs d RSI) 8)',
                 '4 (argc d) 2', '6 (argc d) 3', 'jobCount stop <= 0', '0 < jobCount stop',
                 'Route f b sp (regs stop RAX) (dmem stop) (offset (regs d RSI) 16)',
                 'State (jobTest (retData stop) more) (site b 1499596),skip more')),
    )
    for source, keys in claims:
        for key in keys:
            require(key in source, 'Rocq statement ' + key)
    require(sha(elf) == ELF_SHA, 'unexpected ELF')
    return dict(scope='static main strtol return and open request', elf_sha256=sha(elf),
                instructions=12, code_bytes=42, rva=1498336, file_offset=1494240,
                no_option_join=1498353, invalid_jobs=1499596, wrong_argc=1499077,
                open_plt=2633312, open_slot=2642400, open_return=1498378,
                source_sha256={name: sha(s.encode()) for name, s in src.items()},
                proof_acceptance=False, full_port_complete=False)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--elf', required=True, type=Path)
    parser.add_argument('--source', default=meta.SOURCE.parent, type=Path)
    args = parser.parse_args()
    image = args.elf.read_bytes()
    require(sha(image) == ELF_SHA, 'unexpected ELF')
    print(json.dumps(inspect(image, instructions(args.elf), sources(args.source)),
                     indent=2, sort_keys=True))
