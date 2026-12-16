"""Inspect the initial and back-edge instructions of the pinned main advice loop."""
from argparse import ArgumentParser
import json
from pathlib import Path
from inspect_x64_main_setup import (
    CONSTANTS, ELF_SHA, instructions, literal, meta, one, require, sha,
)

ENTRY = ('leaCount', 'loadCount', 'testCount', 'skipSlots', 'leaOffset',
         'loadOffset', 'leaStride', 'loadStride', 'combineHigh', 'readRegion',
         'addRegion', 'combineLow', 'padLow', 'enterHint')
ADVANCE = ('highNext', 'lowNext', 'decCount', 'jumpDone')
U64 = 1 << 64
HUGE = 1 << 21
FILES = ('X64MainAdvance.v', 'X64MainLoop.v', 'X64MainLoopEntry.v',
         'X64MainLoopChain.v', 'X64MainLoopRun.v')


def sources(directory):
    return {file: (directory / file).read_text('ascii') for file in FILES}


def inspect(image, decoded, src):
    advance, loop, entry, chain, run = [src[file] for file in FILES]
    loads = meta.check_header(image[:680])

    def block(source, names, label, start, stop):
        parts = one(r'Definition ' + label + r' := ([\s\w+]+)\.', source)
        require(tuple(p.strip() for p in parts.split('++')) == names, 'order ' + label)
        content = [literal(source, n) for n in names]
        require(content == [bs for a, (bs, _) in decoded.items() if start <= a < stop],
                'disassembly ' + label)
        pos = meta.file_offset(loads, start, stop-start, 5)
        require(pos == start - 4096 and b''.join(content) == image[pos:pos+stop-start],
                'instruction bytes ' + label)
        return content

    initial = block(entry, ENTRY, 'entryText', 1498752, 1498811)
    update = block(advance, ADVANCE, 'updateText', 1498816, 1498827)
    require(image[1494715:1494720].hex() == '0f1f440000', 'padding')

    def relative(a, raw, n):
        return a + len(raw) + int.from_bytes(raw[-n:], 'little', signed=True)

    require(relative(1498765, initial[3], 1) == 1498871, 'zero count target')
    require(relative(1498809, initial[-1], 1) == 1498827, 'first range')
    require(relative(1498825, update[-1], 1) == 1498871, 'done target')
    require([bs.hex() for bs in update] == ['4d01e5', '4c01e3', '48ffcd', '742c'],
            'advance registers or branch')
    require(initial[8].hex() == '4e8d2c20' and initial[9].hex() == '488b0c24' and
            initial[10].hex() == '4901cd' and initial[11].hex() == '488d1c08' and
            initial[12].hex() == '4881c3ffff3f00', 'SIB indices, stack and initial bounds')
    data = {}
    for name, (a, addr, expected) in CONSTANTS.items():
        require(relative(a, decoded[a][0], 4) == addr, 'RIP data pointer')
        pos = meta.file_offset(loads, addr, 8, 4)
        data[name] = int.from_bytes(image[pos:pos+8], 'little')
        require(data[name] == expected, name + ' value')
        if name != 'ca_region_size':
            claim = f'FileAt f {addr} (AguaLELFCallerStack.savedWord (W {expected}))'
            require(claim in entry, 'file-backed constant ' + name)

    for claim in ('FileAt f 1494656 entryText', 'EntryAt m b := BytesAt m (site b 1498752)',
                  'Slot d 0 (W base)', 'drive loopExecute 14 (State d (site b 1498752)) bits',
                  'State out (site b 1498827),skip bits', 'Cursor base 0 out'):
        require(claim in entry, 'entry claim ' + claim)
    for claim in ('FileAt f 1494720 updateText', 'AdvanceAt m b := BytesAt m (site b 1498816)',
                  'if (UB prefix =? 72) && (UB op =? 255)', 'Some (RCX, Reg r, 1%nat)',
                  'Flags (cf (status d)) (pf f) (af f) (zf f) (sf f) (ofl f)',
                  'if U (regs d RBP) =? 1 then 1498871 else 1498827'):
        require(claim in advance, 'advance claim ' + claim)
    for k, n in [('regionSize', 'ca_region_size'), ('wordStart', 'ca_w0'),
                 ('stride', 'ca_slot'), ('count', 'ca_nw')]:
        require(f'Definition {k} : Z := {data[n]}.' in loop, 'loop constant ' + k)
    for claim in ('Definition huge : Z := 2097152.', 'regs d R12 = W stride',
                  'W (start base i + 4194303)', 'W (start base i + stride)',
                  'W (count - i)', 'if i+1 =? count then 1498871 else 1498827',
                  'State out (site b 2633440),skip (skip bits)',
                  'drive loopExecute 5 (State d (site b 1498869))'):
        require(claim in loop, 'loop claim ' + claim)
    for claim in ('drive loopExecute 23 (State d (site b 1498752))',
                  'drive loopExecute 14 (State d (site b 1498869))',
                  'drive loopExecute 5 (State d (site b 1498869))',
                  'dmem out = store 8 (dmem prior) (callSP prior) (U (site b 1498869))'):
        require(claim in chain, 'chain claim ' + claim)
    ret = meta.file_offset(loads, 1499878, 1, 5)
    require(ret == 1495782 and image[ret] == 195, 'RET witness')
    for claim in ('FileAt f 1495782 returnAccept', 'site b 1499878',
                  'ImageAt f b (dmem out) -> Request b base i prior out',
                  'BytesAt (dmem (machine stop)) (pc stop) returnAccept',
                  'drive loopExecute 1 stop bits = Some (State d (site b 1498869),bits)',
                  'Visits act b base 180 0 d out', 'State final (site b 1498871)',
                  'U (lo next) > U (hi out)'):
        require(claim in run, 'run claim ' + claim)
    require(sha(image) == ELF_SHA, 'ELF digest')
    size, stride, off, count = [data[k] for k in ('ca_region_size', 'ca_slot', 'ca_w0', 'ca_nw')]
    require(off + stride * count + 16 == size, 'region extent')
    bases = [0, 1, HUGE-1, HUGE, HUGE+1, 0x40000000, U64-size-1, U64-size]
    for base in bases:
        rbp, r13, rbx = count, base + off + stride, base + off + 4194303
        previous_end = base
        for i in range(count):
            s = base + off + stride*i
            require((r13, rbx, rbp) == (s + stride, s + 4194303, count-i), 'cursor')
            lo = rbx & -HUGE
            hi = (r13 & -HUGE) - HUGE
            require(s + HUGE <= lo < s + 2*HUGE, 'lower rounding')
            require(s + stride - 2*HUGE < hi <= s + stride - HUGE, 'upper rounding')
            require(previous_end <= lo < hi < base + size and lo % HUGE == hi % HUGE == 0,
                    'nonempty, aligned and disjoint')
            previous_end = hi
            r13 = (r13 + stride) % U64
            rbx = (rbx + stride) % U64
            rbp -= 1
            require((rbp == 0) == (i == 179), 'JE target')
    return dict(scope='static main advice entry and update', elf_sha256=sha(image),
                source_sha256={file:sha(source.encode()) for file, source in src.items()},
                initial_rva=1498752, update_rva=1498816, instructions=18, code_bytes=70,
                padding=5, test_return_offset=ret, data=data, sampled_cursors=len(bases)*count,
                proof_acceptance=False, full_port_complete=False)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--elf', type=Path, required=True)
    parser.add_argument('--source', type=Path, default=meta.SOURCE.parent)
    args = parser.parse_args()
    image = args.elf.read_bytes()
    require(sha(image) == ELF_SHA, 'unexpected image')
    print(json.dumps(inspect(image, instructions(args.elf), sources(args.source)),
                     indent=2, sort_keys=True))
