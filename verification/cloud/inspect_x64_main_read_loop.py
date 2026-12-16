"""Inspect the buffered-read cycle and its reference service's return byte."""
from argparse import ArgumentParser
import json
from pathlib import Path

from inspect_x64_main_setup import ELF_SHA, instructions, literal, meta, one, require, sha

FILES = tuple('X64MainRead'+k+'.v' for k in ('Back', 'Bytes', 'Step', 'Loop', 'Witness'))
SHARED = ('X64MainReadStart.v', 'X64MainReadRequest.v', 'X64MainReadEOF.v',
          'X64MainMapReturn.v', 'X64OutputBytes.v')
BLOCKS = (
    (6, 'readText', 1498592, 1498609,
     'destPtr ++ capacity ++ remaining ++ copyDescriptor ++ (B 232 :: readDisp)',
     '4b8d3437 4c89ea 4c29f2 89ef e8bf501100'),
    (7, 'signText', 1498609, 1498614, 'testRead ++ jumpCount', '4885c0 7939'),
    (7, 'countText', 1498671, 1498679, 'addCount ++ testRead ++ jumpEnd',
     '4901c6 4885c0 740b'),
    (0, 'backText', 1498679, 1498690, 'doubleCount ++ cmpCap ++ toRead ++ toRealloc',
     '4f8d2436 4d39ee 75a0 ebc9'),
    (7, 'endText', 1498690, 1498697, 'copyDescriptor ++ (B 232 :: endDisp)', '89ef e847501100'),
)


def sources(folder, previous):
    return {k: ((folder if k in FILES else previous) / k).read_text(encoding='ascii')
            for k in FILES+SHARED}


def inspect(elf, decoded, src):
    loads = meta.check_header(elf[:680])

    def read(a, n):
        pos = meta.file_offset(loads, a, n, 5)
        return elf[pos:pos+n]

    def rel(a, width=4):
        bs = decoded[a][0]
        return a + len(bs) + int.from_bytes(bs[-width:], 'little', signed=True)

    def body(s, part):
        if part.startswith('('):
            *prefix, disp = part[1:-1].split(' :: ')
            return bytes(int(op[2:]) for op in prefix) + literal(s, disp)
        if part == 'copyDescriptor':
            s = src[SHARED[3]]
        elif part in ('doubleCount', 'cmpCap'):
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
    require(rel(1498604) == 2633392 and '<read@plt>' in decoded[1498604][1], 'read call')
    require(rel(1498612, 1) == 1498671 and rel(1498677, 1) == 1498690, 'nonnegative/EOF')
    require(rel(1498686, 1) == 1498592 and rel(1498688, 1) == 1498635, 'repeat/growth')
    require(read(1498635, 3).hex() == '4d85f6', 'growth target')
    require(rel(1498692) == 2633360 and '<close@plt>' in decoded[1498692][1], 'close call')
    require(read(1498697, 7).hex() == '488d056eebffff', 'region target')
    require(meta.file_offset(loads, 1499878, 1, 5) == 1495782 and
            read(1499878, 1) == literal(src[SHARED[4]], 'returnAccept') == b'\xc3', 'witness RET')
    claims = (
        ('1498686 1498688 1498592 (-96)', '1498690 (-55) 1498635',
         'regs d R14 <> regs d R13', 'regs d R14 = regs d R13',
         'drive closeExecute 3 (State d (site b 1498679))',
         'drive closeExecute 4 (State d (site b 1498679))'),
        ('U ptr + U cap <= Z.of_nat sp', 'BytesAt (dmem sent) ptr xs',
         'after (offset ptr i) = before (offset ptr i)', 'BytesAt (dmem stop) (regs sent RSI) ys',
         'BytesAt (dmem stop) ptr (xs ++ ys)', 'store 8 m (address sp) (U v)',
         'U (regs sent RDX) = U cap - amount xs'),
        ('PrefixFrame ptr xs (dmem sent) (dmem stop)', 'regs stop RAX = used ys',
         'amount (xs ++ ys) < U cap', 'amount (xs ++ ys) = U cap',
         'drive readExecute 14 (State stop p) bits', 'drive readExecute 10 (State stop p) bits',
         'drive readExecute 8 (State stop p) bits', 'regs out R12 = add cap cap',
         'CloseAtCall false f b sp jobs desc (used xs) ptr out', 'BytesAt (dmem out) ptr xs'),
        ('act (List.length xs) ys (State sent (site b 2633392))',
         'amount ys < U (regs sent RDX)', 'Schedule act f b sp jobs desc cap ptr (xs ++ ys) tail',
         'Nonempty ys -> PrefixRead', 'used (List.concat chunks)', 'BytesAt (dmem out) ptr (List.concat chunks)',
         'drive readExecute 1 (State stop p) rest', 'State d (site b 1498697)',
         'InputReady f b sp jobs (used input) ptr d', 'BytesAt (dmem d) ptr input'),
        ('nth_error ys (Z.to_nat (U q - U dst))', 'RAX (used ys)', 'skipn n input = ys ++ tail',
         'FileAt f 1495782 returnAccept', 'site b 1499878', '2642696+b <= U ptr',
         'Schedule (sample b (List.concat chunks))', 'Finishes (closeSample b)'),
    )
    for file, keys in zip(FILES, claims):
        for key in keys:
            require(key in src[file], file+' claim '+key)
    require(sha(elf) == ELF_SHA, 'unexpected ELF')
    return dict(scope='static successful read loop to close', elf_sha256=sha(elf),
                ranges=ranges, instructions=sum(r['instructions'] for r in ranges),
                code_bytes=sum(r['length'] for r in ranges), witness_ret=1499878,
                repeat=1498592, growth=1498635, close_plt=2633360, read_plt=2633392,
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
