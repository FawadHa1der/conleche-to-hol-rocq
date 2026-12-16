"""Check the outgoing buffered read, both close paths and shared region setup."""
from argparse import ArgumentParser
import json
from pathlib import Path
from struct import unpack

from inspect_x64_main_setup import ELF_SHA, instructions, literal, meta, one, require, sha

FILES = tuple('X64Main' + n + '.v' for n in
              ('CloseDecode', 'Close', 'RegionSetup', 'RegionCall', 'RegionReturn',
               'RegionDispatch', 'ReadRequest', 'ReadEOF', 'RegionChain'))
BLOCKS = (
    (1, 'exitText', 1498486, 1498498, 'setMapped ++ toRegion',
     'c6055b75110001 e9c7000000'),
    (6, 'readText', 1498592, 1498609,
     'destPtr ++ capacity ++ remaining ++ copyDescriptor ++ (B 232 :: readDisp)',
     '4b8d3437 4c89ea 4c29f2 89ef e8bf501100'),
    (7, 'signText', 1498609, 1498614, 'testRead ++ jumpCount', '4885c0 7939'),
    (7, 'countText', 1498671, 1498679, 'addCount ++ testRead ++ jumpEnd',
     '4901c6 4885c0 740b'),
    (7, 'endText', 1498690, 1498697, 'copyDescriptor ++ (B 232 :: endDisp)', '89ef e847501100'),
    (2, 'setupText', 1498697, 1498738,
     'leaSize ++ getSize ++ noHint ++ spillSize ++ readWrite ++ anonPrivate ++ noFile ++ '
     'zeroOffset ++ (B 232 :: regionDisp)',
     '488d056eebffff 488b30 31ff 4889742408 ba03000000 b922400000 41b8ffffffff 4531c9 e80e501100'),
    (4, 'resultText', 1498738, 1498752, 'saveBase ++ cmpFailed ++ (B 15 :: B 132 :: failureDisp)',
     '48890424 4883f8ff 0f84ae030000'),
)

# The two shared instruction literals live in the previously checked MapReturn module.
SHARED = 'X64MainMapReturn.v'


def sources(path, previous):
    result = {name: (path / name).read_text(encoding='ascii') for name in FILES}
    result[SHARED] = (previous / SHARED).read_text(encoding='ascii')
    return result


def inspect(elf, decoded, src):
    loads = meta.check_header(elf[:680])

    def read(a, n, flags=5):
        pos = meta.file_offset(loads, a, n, flags)
        return elf[pos:pos+n]

    def rel(a, width=4, trailing=0):
        bs = decoded[a][0]
        end = len(bs) - trailing
        return a + len(bs) + int.from_bytes(bs[end-width:end], 'little', signed=True)

    def body(s, part):
        if part.startswith('('):
            *prefix, disp = part[1:-1].split(' :: ')
            return bytes(int(op[2:]) for op in prefix) + literal(s, disp)
        return literal(src[SHARED] if part in ('copyDescriptor', 'cmpFailed') else s, part)

    ranges = []
    for index, label, start, stop, names, pinned in BLOCKS:
        s = src[FILES[index]]
        parts = one(r'Definition ' + label + r' := ([\s\w+():]+)\.', s)
        require(' '.join(parts.split()) == names, 'order ' + label)
        code = [body(s, part) for part in names.split(' ++ ')]
        require([bs.hex() for bs in code] == pinned.split(), 'literal ' + label)
        require(code == [bs for a, (bs, _) in decoded.items() if start <= a < stop],
                'disassembly ' + label)
        require(meta.file_offset(loads, start, stop-start, 5) == start-4096 and
                b''.join(code) == read(start, stop-start), 'instruction bytes ' + label)
        require(f'FileAt f {start-4096} {label}' in s and
                f'BytesAt m (site b {start}) {label}' in s, 'Rocq range ' + label)
        ranges.append(dict(label=label, rva=start, file_offset=start-4096,
                           length=stop-start, instructions=len(code)))

    require(read(1498481, 5) == b'\xe8\x1a\x51\x11\x00', 'mapped close call')
    require(rel(1498481) == rel(1498692) == 2633360 and rel(1498493) == 1498697, 'close paths')
    require(rel(1498612, 1) == 1498671 and rel(1498677, 1) == 1498690, 'read branches')
    require(rel(1498746) == 1499694, 'region failure')
    require(read(1498752, 7).hex() == '488d055febffff', 'slot loop start')
    flag = rel(1498486, trailing=1)
    require(flag == 2642648 and '<in_mapped>' in decoded[1498486][1], 'flag RIP-relative target')
    require(any(p[1] == 6 and p[3]+p[5] <= flag < p[3]+p[6] for p in loads), 'flag in writable BSS')
    addr = rel(1498697)
    require(addr == 1493438 and '<ca_region_size>' in decoded[1498697][1], 'region size target')
    size = int.from_bytes(read(addr, 8, 4), 'little')
    require(size == 6253472382992, 'region constant')
    tags = meta.check_dynamic(read(0x283fc0, 416, 6))
    meta.check_relas(read(tags[7], tags[8]+tags[2], 4), tags, loads)
    require(all(not (a <= flag < a+8) for a in
                (unpack('<Q', read(r, 8, 4))[0] for r in range(tags[7], tags[7]+tags[8]+tags[2], 24))),
            'flag overlaps relocation')
    for name, pc, plt, slot, i in [('read', 1498604, 2633392, 2642440, 13),
                                   ('close', 1498692, 2633360, 2642424, 11),
                                   ('mmap', 1498733, 2633344, 2642416, 10)]:
        require(rel(pc) == plt and f'<{name}@plt>' in decoded[pc][1], name + ' call')
        jump = read(plt, 6)
        require(jump[:2] == b'\xff\x25' and
                plt + 6 + int.from_bytes(jump[2:], 'little', signed=True) == slot, name + ' GOT')
        require(unpack('<QQq', read(tags[23]+24*(i-3), 24, 4)) == (slot, (i << 32)+7, 0),
                name + ' JUMP_SLOT')
        ident, info, other, section, value, count = unpack('<IBBHQQ', read(tags[6]+24*i, 24, 4))
        require((info, other, section, value, count) == (18, 0, 0, 0, 0) and
                read(tags[5]+ident, len(name)+1, 4) == name.encode()+b'\0', name + ' import')
        require(read(tags[0x6ffffff0]+2*i, 2, 4) == b'\x03\x00' and
                unpack('<IHHII', read(tags[0x6ffffffe]+16, 16, 4)) == (0x09691a75, 0, 3, 300, 16)
                and read(tags[5]+300, 12, 4) == b'GLIBC_2.2.5\0', name + ' version')

    claims = (
        ('match mapExecute s with', 'if UB modrm =? 5', 'signedLE 4 tail, nth_error tail 4',
         'regOf (code-184+8), unsignedLE 4 tail', 'writeMem 1 d (add n (W delta)) (W (UB imm))',
         'UpperImm r x => runExtra d n (Imm32 r x)'),
        ('indicator b := site b 2642648', 'install f b value old (indicator b) = Some (B 0)',
         'RipByte 1144155 (B 1)', 'if mapped then 1498486 else 1498697',
         'drive closeExecute (if mapped then 3%nat else 1%nat)',
         'InputReady f b sp jobs size ptr out', 'dmem out = resultMem mapped b (dmem stop)',
         'mapped = true -> dmem out (indicator b) = Some (B 1)'),
        ('FileAt f 1493438 (AguaLELFCallerStack.savedWord (W regionSize))',
         'leaSize RAX (-5266) 1493438', 'getSize RAX RSI (W regionSize)',
         'sizeWord d := offset (regs d RSP) 8', 'UpperImm R8 4294967295',
         'direct_call b 1498733 1498738 2633344 1134606'),
        (r'regs out RDI = W 0 /\ regs out RSI = W regionSize',
         r'regs out RDX = W 3 /\ regs out RCX = W 16418',
         r'regs out R8 = W 4294967295 /\ regs out R9 = W 0',
         'store 8 m (address (sp+16)) (U (W regionSize))',
         '(address sp) (U (site b 1498738))', 'drive closeExecute 9 (State d (site b 1498697))'),
        ('if X64Words.eqb w (W (-1)) then 1499694 else 1498752',
         'store 8 (dmem stop) (address (sp+8)) (U (regs stop RAX))',
         'drive closeExecute 4 (State stop p) bits', 'drive closeExecute 23 (State d (site b 1498752))',
         'Visits act b base 180 0 d out', 'Returns act f b base', 'Kept d final'),
        ('Slot final 32 mode', 'Slot final 0 base', 'Slot final 8 (W regionSize)',
         'drive closeExecute 10 (State final (site b 1498871))',
         'drive closeExecute 12 (State final (site b 1498871))',
         'State out (startPC b)', 'State out (site b 1500476)', 'U (site b 1498924)',
         'X64ELFMainCall.call_step', 'to_phase_a b final'),
        ('regs out RSI = add ptr size', 'regs out RDX = sub cap size',
         'direct_call b 1498604 1498609 2633392 1134783',
         'drive closeExecute 5 (State d (site b 1498592))'),
        ('0 <= X64Words.S (regs stop RAX)', 'direct_call b 1498692 1498697 2633360 1134663',
         'if U (regs d RAX) =? 0 then 1498690 else 1498679',
         'drive closeExecute 8 (State stop p) bits', 'drive closeExecute 6 (State stop p) bits',
         'CloseAtCall false f b sp jobs desc size ptr out',
         'InputReady f b sp jobs (add (regs stop RAX) size) ptr out'),
        ('if mapped then 3 else 1', 'drive closeExecute (closeLength mapped) (State stop p) bits',
         'dmem req = regionStores b sp (resultMem mapped b (dmem stop))',
         'alloc (State req (site b 2633344)) (State reply q)',
         'RegionFrame b sp req reply q', 'drive closeExecute 4 (State reply q) after',
         'drive closeExecute 23 (State d (site b 1498752)) after',
         'Visits act b base 180 0 d first hints final rest',
         'Issued b sp mode size ptr base final rest', 'Serial Few', 'Phase Many'),
    )
    for file, keys in zip(FILES, claims):
        for key in keys:
            require(key in src[file], file + ' claim ' + key)
    require(sha(elf) == ELF_SHA, 'unexpected ELF')
    return dict(scope='static buffered read, close, region setup and result', elf_sha256=sha(elf),
                ranges=ranges, instructions=sum(r['instructions'] for r in ranges),
                code_bytes=sum(r['length'] for r in ranges), in_mapped=flag,
                region_size=size, mmap_plt=2633344, read_plt=2633392, close_plt=2633360,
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
