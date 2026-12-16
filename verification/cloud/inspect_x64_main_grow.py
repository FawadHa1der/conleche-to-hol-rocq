"""Inspect the exact-fill, realloc, success, overflow and null branches."""
from argparse import ArgumentParser
import json
from pathlib import Path
from struct import unpack

from inspect_x64_main_setup import ELF_SHA, instructions, literal, meta, one, require, sha

FILES = tuple('X64MainGrow'+k+'.v' for k in
              ('Code', 'Call', 'Branch', 'Return', 'Next', 'Loop', 'Witness'))
SHARED = ('X64OutputBytes.v', 'X64MainReadBack.v')
BLOCKS = (
    (0, 'growText', 1498635, 1498671,
     'testFull ++ (B 15 :: B 136 :: overflowDisp) ++ passOld ++ '
     'passDouble ++ (B 232 :: reallocDisp) ++ replacePtr ++ replaceCap ++ testNew ++ useNew ++ toFailure',
     '4d85f6 0f88f4030000 4c89ff 4c89e6 e8b1501100 4989c7 4d89e5 4885c0 75b6 e9c2030000'),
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
    require(read(1498688, 2) == literal(src[SHARED[1]], 'toRealloc') == b'\xeb\xc9'
            and rel(1498688, 1) == 1498635, 'incoming growth')
    require(rel(1498638) == 1499656 and read(1499656, 7).hex() == '488d35322fe9ff', 'overflow')
    require(rel(1498664, 1) == 1498592 and read(1498592, 4).hex() == '4b8d3437', 'read continuation')
    require(rel(1498666) == 1499633 and read(1499633, 5).hex() == 'e8ca4c1100', 'failure')
    require(read(1499878, 1) == literal(src[SHARED[0]], 'returnAccept') == b'\xc3', 'witness RET')
    tags = meta.check_dynamic(read(0x283fc0, 416, 6))
    meta.check_relas(read(tags[7], tags[8]+tags[2], 4), tags, loads)
    for name, pc, plt, slot, i in [('realloc', 1498650, 2633424, 2642456, 15)]:
        require(rel(pc) == plt and f'<{name}@plt>' in decoded[pc][1], name+' call')
        jump = read(plt, 6)
        require(jump[:2] == b'\xff\x25' and
                plt + 6 + int.from_bytes(jump[2:], 'little', signed=True) == slot, name+' GOT')
        require(unpack('<QQq', read(tags[23]+24*(i-3), 24, 4)) == (slot, (i << 32)+7, 0),
                name+' JUMP_SLOT')
        ident, info, other, section, value, count = unpack('<IBBHQQ', read(tags[6]+24*i, 24, 4))
        require((info, other, section, value, count) == (18, 0, 0, 0, 0) and
                read(tags[5]+ident, len(name)+1, 4) == name.encode()+b'\0', name+' import')
        ver, offset, sym, hashnum, label = (3, 16, 300, 157882997, b'GLIBC_2.2.5\0')
        require(int.from_bytes(read(tags[0x6ffffff0]+2*i, 2, 4), 'little') == ver and
                unpack('<IHHII', read(tags[0x6ffffffe]+offset, 16, 4)) == (hashnum, 0, ver, sym, 16)
                and read(tags[5]+sym, len(label), 4) == label, name+' version')
    claims = (
        ('1498638 1498644 1499656 1012', '1498650 1498655 2633424 1134769',
         'negb (U (regs d R14) <? halfModulus)', 'U (add cap cap) = U cap + U cap'),
        ('regs req RDI = ptr', 'regs req RSI = add cap cap', 'U (regs req RSI) = U cap + U cap',
         'regs req R12 = add cap cap', 'amount xs = U cap', 'BytesAt (dmem req) ptr xs',
         'halfModulus <= U cap', 'drive readExecute 12', 'drive readExecute 15',
         'site b 1499656', 'site b 2633424', 'site b 1498655'),
        ('1498664 1498666 1498592 (-74)', '1498671 962 1499633', 'regs d RAX = W 0',
         'regs d RAX <> W 0', 'drive readExecute 5', 'drive readExecute 4'),
        ('dmem stop (offset (regs stop RAX) i) = dmem req (offset (regs req RDI) i)',
         'Below sp (regs stop RAX) (add cap cap)', 'drive readExecute 6', 'drive readExecute 10',
         'site b 1499633', 'site b 2633392', 'U (regs out RDX) = U cap',
         'PrefixRead f b sp jobs desc (add cap cap) (regs stop RAX) xs out'),
        ('2642696+b <= U ptr', 'amount ys <= U (regs sent RDX)', 'amount (xs ++ ys) = U cap',
         'amount input < halfModulus', 'Cursor f b sp jobs desc cap', 'skip (triple bits)',
         'grow (State req (site b 2633424)) (State reply q)'),
        ('pending = ys ++ tail', 'Nonempty ys', 'input = xs ++ pending',
         '(List.length suffix < n)%nat', 'drive readExecute 8', 'drive readExecute 1',
         'site b 1498697', 'InputReady f b sp jobs (used input) result d',
         'BytesAt (dmem d) result input'),
        ('2642696+b + 2 * amount input <= Z.of_nat sp', 'resizeSample b',
         'FileAt f 1495782 returnAccept', 'Stream (sample b input) (resizeSample b)',
         'amount [x] <= U (regs sent RDX)', 'site b 1499878', 'BytesAt (dmem d) result input'),
    )
    for file, keys in zip(FILES, claims):
        for key in keys:
            require(key in src[file], file+' claim '+key)
    require(sha(elf) == ELF_SHA, 'unexpected ELF')
    return dict(scope='static exact-fill and realloc path', elf_sha256=sha(elf),
                ranges=ranges, instructions=sum(r['instructions'] for r in ranges),
                code_bytes=sum(r['length'] for r in ranges), witness_ret=1499878,
                overflow=1499656, read_again=1498592, failure=1499633,
                realloc_plt=2633424, realloc_slot=2642456, realloc_version='GLIBC_2.2.5',
                realloc_return=1498655, source_sha256={name: sha(s.encode()) for name, s in src.items()},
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
