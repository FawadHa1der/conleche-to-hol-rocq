"""Inspect the fallback from failed or skipped mmap to the read call in main."""
from argparse import ArgumentParser
import json
from pathlib import Path
from struct import unpack

from inspect_x64_main_setup import ELF_SHA, instructions, literal, meta, one, require, sha

FILES = tuple('X64MainRead'+k+'.v' for k in
              ('Fallback', 'Size', 'Malloc', 'Nop', 'Start', 'Entry', 'Chain'))
SHARED = ('X64MainMapReturn.v', 'X64MainReadRequest.v')
BLOCKS = (
    (0, 'fallbackText', 1498498, 1498516,
     'savePath ++ secondPtr ++ copyDescriptor ++ (B 232 :: secondDisp)',
     '4c89e3 488db424b8000000 89ef e8dc501100'),
    (1, 'sizeText', 1498516, 1498554,
     'statSize ++ plusOne ++ sizeTest ++ sizeDefault ++ ifSmall ++ statusTest ++ ifError ++ '
     'passSize ++ (B 232 :: mallocDisp)',
     '488b8c24e8000000 4c8d6901 4885c9 b900000100 4c0f4ee9 85c0 4c0f45e9 4c89ef e8e6501100'),
    (4, 'startText', 1498554, 1498592,
     'ptrTest ++ (B 15 :: B 132 :: failDisp) ++ saveMapping ++ resetCount ++ doubleCount ++ '
     'cmpCap ++ toGrowth ++ padding',
     '4885c0 0f842e040000 4989c7 4531f6 4f8d2436 4d39ee 7439 66666666662e0f1f840000000000'),
    (8, 'readText', 1498592, 1498609,
     'destPtr ++ capacity ++ remaining ++ copyDescriptor ++ (B 232 :: readDisp)',
     '4b8d3437 4c89ea 4c29f2 89ef e8bf501100'),
)


def sources(folder, previous):
    return {k: ((folder if k in FILES else previous) / k).read_text(encoding='ascii')
            for k in FILES+SHARED}


def inspect(elf, decoded, src):
    loads = meta.check_header(elf[:680])

    def read(a, n, flags=5):
        pos = meta.file_offset(loads, a, n, flags)
        return elf[pos:pos+n]

    def rel(a, width=4):
        bs = decoded[a][0]
        return a + len(bs) + int.from_bytes(bs[-width:], 'little', signed=True)

    def body(s, part):
        if part.startswith('('):
            *prefix, disp = part[1:-1].split(' :: ')
            return bytes(int(op[2:]) for op in prefix) + literal(s, disp)
        if part == 'padding':
            s = src[FILES[3]]
        if part in ('copyDescriptor', 'saveMapping'):
            s = src[SHARED[0]]
        return literal(s, part)

    ranges = []
    for index, label, start, stop, names, pinned in BLOCKS:
        s = src[(FILES+SHARED)[index]]
        parts = one(r'Definition ' + label + r' := ([\s\w+():]+)\.', s)
        require(' '.join(parts.split()) == names, 'order '+label)
        code = [body(s, part) for part in names.split(' ++ ')]
        require([bs.hex() for bs in code] == pinned.split(), 'literal '+label)
        require(code == [bs for a, (bs, _) in decoded.items() if start <= a < stop],
                'disassembly '+label)
        require(meta.file_offset(loads, start, stop-start, 5) == start-4096 and
                b''.join(code) == read(start, stop-start), 'instruction bytes '+label)
        require(f'FileAt f {start-4096} {label}' in s and
                f'BytesAt m (site b {start}) {label}' in s, 'Rocq range '+label)
        ranges.append(dict(label=label, rva=start, file_offset=start-4096,
                           length=stop-start, instructions=len(code)))
    pos = 1498498
    for r in ranges:
        require(r['rva'] == pos, 'gap in fallback')
        pos += r['length']
    require(pos == 1498609 and 'nop' in decoded[1498578][1], 'read continuation')
    for a, expect in [(1498407, '7559'), (1498442, '7536'), (1498474, '7416')]:
        require(read(a, 2).hex() == expect and rel(a, 1) == 1498498, 'incoming fallback')
    buf = 8+int.from_bytes(decoded[1498501][0][-4:], 'little', signed=True)
    field = 8+int.from_bytes(decoded[1498516][0][-4:], 'little', signed=True)
    require(buf == 192 and field == 240 and field-buf == 48, 'stat offsets')
    require(rel(1498557) == 1499633 and rel(1498576, 1) == 1498635, 'malloc or growth branch')
    require(read(1499633, 5).hex() == 'e8ca4c1100' and read(1498635, 3).hex() == '4d85f6',
            'branch continuation')

    tags = meta.check_dynamic(read(0x283fc0, 416, 6))
    meta.check_relas(read(tags[7], tags[8]+tags[2], 4), tags, loads)
    for name, pc, plt, slot, i in [('fstat', 1498511, 2633328, 2642408, 9),
                                   ('malloc', 1498549, 2633376, 2642432, 12),
                                   ('read', 1498604, 2633392, 2642440, 13)]:
        require(rel(pc) == plt and f'<{name}@plt>' in decoded[pc][1], name+' call')
        jump = read(plt, 6)
        require(jump[:2] == b'\xff\x25' and
                plt + 6 + int.from_bytes(jump[2:], 'little', signed=True) == slot, name+' GOT')
        require(unpack('<QQq', read(tags[23]+24*(i-3), 24, 4)) == (slot, (i << 32)+7, 0),
                name+' JUMP_SLOT')
        ident, info, other, section, value, count = unpack('<IBBHQQ', read(tags[6]+24*i, 24, 4))
        require((info, other, section, value, count) == (18, 0, 0, 0, 0) and
                read(tags[5]+ident, len(name)+1, 4) == name.encode()+b'\0', name+' import')
        ver, offset, sym, hashnum, label = ((5, 32, 312, 110530995, b'GLIBC_2.33\0') if i == 9 else
                                           (3, 16, 300, 157882997, b'GLIBC_2.2.5\0'))
        require(int.from_bytes(read(tags[0x6ffffff0]+2*i, 2, 4), 'little') == ver and
                unpack('<IHHII', read(tags[0x6ffffffe]+offset, 16, 4)) == (hashnum, 0, ver, sym, 16)
                and read(tags[5]+sym, len(label), 4) == label, name+' version')
    claims = (
        ('regs out RSI = address (sp+192)', 'statBuf d := offset (regs d RSP) 184',
         'drive closeExecute 4 (State d (site b 1498498))',
         'direct_call b 1498511 1498516 2633328 1134812', 'Fallback f b sp jobs path desc m d'),
        ('if rc =? 0 then', 'if 0 <? X64Words.S size then W (U size + 1) else W 65536',
         '1 <= U (wanted rc size) <= halfModulus', 'Slot d 232 size',
         'Cmov CLE R13 (Reg RCX)', 'Cmov CNE R13 (Reg RCX)', 'Imm32 RCX 65536',
         'drive closeExecute 7 (State d (site b 1498516))'),
        ('direct_call b 1498549 1498554 2633376 1134822', 'load 8 (dmem stop) (address (sp+240))',
         'drive closeExecute 10 (State stop p) bits', '(wanted (low stop RAX) size) out'),
        ('match closeExecute s with', '(UB cs =? 46)', '(UB esc =? 15)', '(UB op =? 31)',
         'decodeRM 0 tail', 'Some (RAX,Mem _,6%nat)', 'offset p 14 in ExecAccess p n (Done (State d n))',
         'drive readExecute 1 (State d (site b 1498578))'),
        ('if U (regs d RAX) =? 0 then 1499633 else 1498563',
         'ScalarExtra (Zero32 R14)', 'Lea R12 (Addr R14 (Some (R14,Sc1)) 0)',
         'Cmp (Reg R14) (RM (Reg R13))', '1498576 1498578 1498635 57',
         'drive readExecute 6 (State d (site b 1498563))'),
        ('BufferFrame b sp sent stop p', 'regs stop R13 = regs sent R13',
         r'regs out RSI = ptr /\ regs out RDX = cap', 'regs stop RAX = W 0 ->',
         'regs stop RAX <> W 0 ->', 'drive readExecute 14 (State stop p) bits',
         'FirstRead f b sp jobs path desc cap (regs stop RAX) out'),
        ('Reports report f b sp jobs path desc', 'AllocatesBuffer alloc f b sp jobs path desc',
         'drive readExecute 4 (State d (site b 1498498))', 'drive readExecute 10 (State reply p)',
         'drive readExecute 3 (State stop q) rest', 'drive readExecute 14 (State stop q) rest',
         'FirstRead f b sp jobs path desc (wanted (low reply RAX) size) (regs stop RAX) out',
         'Some (State out (site b 2633392),skip (skip rest))'),
    )
    for file, keys in zip(FILES, claims):
        for key in keys:
            require(key in src[file], file+' claim '+key)
    require(sha(elf) == ELF_SHA, 'unexpected ELF')
    return dict(scope='static fallback through first read request', elf_sha256=sha(elf),
                ranges=ranges, instructions=sum(r['instructions'] for r in ranges),
                code_bytes=sum(r['length'] for r in ranges), second_stat=buf, st_size=field,
                fallback=1498498, malloc_failure=1499633, read_plt=2633392,
                source_sha256={name: sha(s.encode()) for name, s in src.items()},
                proof_acceptance=False, full_port_complete=False)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--elf', required=True, type=Path)
    parser.add_argument('--source', default=meta.SOURCE.parent, type=Path)
    parser.add_argument('--previous', default=meta.SOURCE.parent, type=Path)
    args = parser.parse_args()
    image = args.elf.read_bytes()
    require(sha(image) == ELF_SHA, 'unexpected ELF')
    print(json.dumps(inspect(image, instructions(args.elf), sources(args.source, args.previous)),
                     indent=2, sort_keys=True))
