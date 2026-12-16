"""Inspect the open return, saved jobs slot, first fstat CALL and result edges."""
from argparse import ArgumentParser
import json
from pathlib import Path
from struct import unpack

from inspect_x64_main_setup import ELF_SHA, instructions, literal, meta, one, require, sha

FILES = ('X64MainFstat.v', 'X64MainOpenReturn.v')
PARTS = ('testOpen', 'openError', 'saveFd', 'spillJobs', 'bufferPtr', 'passFd',
         '(B 232 :: statDisp)', 'testStat', 'statError')


def sources(folder):
    return {name: (folder / name).read_text(encoding='ascii') for name in FILES}


def inspect(elf, decoded, src):
    stat, ret = (src[name] for name in FILES)
    loads = meta.check_header(elf[:680])

    def read(va, n, flags=4):
        pos = meta.file_offset(loads, va, n, flags)
        return elf[pos:pos+n]

    def target(a, bs, width=4):
        return a + len(bs) + int.from_bytes(bs[-width:], 'little', signed=True)

    parts = one(r'Definition statText := ([\s\w+():]+)\.', stat)
    require(tuple(x.strip() for x in parts.split('++')) == PARTS, 'stat order')
    code = [literal(stat, name) if name[0] != '(' else b'\xe8'+literal(stat, 'statDisp')
            for name in PARTS]
    require(code == [bs for a, (bs, _) in decoded.items() if 1498378 <= a < 1498409],
            'stat disassembly')
    require(meta.file_offset(loads, 1498378, 31, 5) == 1494282 and
            read(1498378, 31, 5) == b''.join(code), 'stat instruction bytes')
    require([bs.hex() for bs in code] ==
            ['85c0', '0f8805050000', '89c5', '48895c2420', '488d742428', '89c7',
             'e84b511100', '85c0', '7559'], 'registers, widths or immediates')
    require(target(1498373, read(1498373, 5, 5)) == 2633312 and
            read(1498373, 5, 5) == decoded[1498373][0] and
            '<open@plt>' in decoded[1498373][1], 'incoming CALL')
    require(target(1498380, code[1]) == 1499671 and
            read(1499671, 5, 5).hex() == 'e8a44c1100', 'open error JS')
    require(target(1498407, code[8], 1) == 1498498 and
            read(1498498, 3, 5).hex() == '4c89e3', 'fstat fallback JNE')
    require(read(1498409, 5, 5).hex() == 'b800f00000', 'fstat success')
    jobs, buf = 8+code[3][-1], 8+code[4][-1]
    require((jobs, buf) == (40, 48) and 8 <= jobs and jobs+8 == buf, 'stack layout')
    require(target(1498400, code[6]) == 2633328 and '<fstat@plt>' in decoded[1498400][1],
            'fstat call')
    jump = read(2633328, 6, 5)
    require(jump[:2] == b'\xff\x25' and target(2633328, jump) == 2642408, 'fstat GOT')
    tags = meta.check_dynamic(read(0x283fc0, 416, 6))
    meta.check_relas(read(tags[7], tags[8]+tags[2]), tags, loads)
    require(unpack('<QQq', read(tags[23]+24*6, 24)) == (2642408, (9 << 32) + 7, 0),
            'fstat JUMP_SLOT')
    ident, info, other, section, value, size = unpack('<IBBHQQ', read(tags[6]+24*9, 24))
    require((info, other, section, value, size) == (18, 0, 0, 0, 0) and
            read(tags[5]+ident, 6) == b'fstat\0', 'fstat import')
    require(read(tags[0x6ffffff0]+2*9, 2) == b'\x05\x00' and
            unpack('<IHHII', read(tags[0x6ffffffe]+32, 16)) == (110530995, 0, 5, 312, 16)
            and read(tags[5]+312, 11) == b'GLIBC_2.33\0', 'fstat version')

    claims = (
        (stat, ('FileAt f 1494282 statText', 'BytesAt m (site b 1498378) statText',
                'fd d := W (low d RAX)', 'jobsWord d := offset (regs d RSP) 32',
                'buffer d := offset (regs d RSP) 40',
                'if sign32 (low d RAX) <? 0 then 1499671 else 1498386',
                'if negb (low d RAX =? 0) then 1498498 else 1498409',
                'direct_call b 1498400 1498405 2633328 1134923',
                'store 8 (dmem d) (jobsWord d) (U (regs d RBX))')),
        (ret, ('RetFrame b sent stop p', 'regs stop RBX = regs sent RBX',
               'regs stop R12 = regs sent R12', 'regs stop RBP = regs sent RBP',
               r'regs out RDI = desc /\ regs out RBP = desc',
               'regs out RSI = address (sp+48)', 'regs out RSP = address sp',
               'load 8 (dmem out) (address (sp+40)) = Some (U jobs)',
               'store 8 (store 8 m (address (sp+40)) (U jobs)) (address sp) (U (site b 1498405))',
               'popped f b sent stop p (site b 1498378)',
               'popped f b sent stop p (site b 1498405)',
               'sign32 (low stop RAX) < 0', '0 <= sign32 (low stop RAX)',
               'drive argvExecute 8 (State stop p) bits',
               'Some (State out (site b 2633328),skip bits)',
               'if negb (low stop RAX =? 0) then 1498498 else 1498409',
               'regs out RSP = address (sp+8)')),
    )
    for source, keys in claims:
        for key in keys:
            require(key in source, 'Rocq statement ' + key)
    require(sha(elf) == ELF_SHA, 'unexpected ELF')
    return dict(scope='static main open return and first fstat', elf_sha256=sha(elf),
                instructions=9, code_bytes=31, rva=1498378, file_offset=1494282,
                jobs_slot=jobs, stat_buffer=buf, open_error=1499671, fstat_plt=2633328,
                fstat_slot=2642408, fstat_return=1498405, fallback=1498498, metadata=1498409,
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
