"""Read-only ELF inspection of the interval between main's stack setup and jobs test."""
from argparse import ArgumentParser
import json
from pathlib import Path
import re
import subprocess

from inspect_x64_decline_image import ELF_SHA, ASM_SHA
from inspect_x64_main_call import MAIN_SHA
from inspect_x64_main_tail import literal, meta, one, require, sha

START, END = 1498273, 1498871
CALLS = (
    'strncmp', '__isoc23_strtol', 'open', 'fstat', 'mmap', 'close',
    'fstat', 'malloc', 'read', '__errno_location', 'realloc', 'close', 'mmap', 'madvise',
)
CONSTANTS = {
    'ca_region_size': (0x16de49, 0x16c9be, 6253472382992),
    'ca_slot': (0x16de99, 0x16c9c6, 34359738368),
    'ca_w0': (0x16de8f, 0x16c9ce, 68719476736),
    'ca_nw': (0x16de80, 0x16c9e6, 180),
}
ENTRY_PARTS = ('saveArgv', 'checkArgc', 'jlUsage', 'saveArgc', 'firstArg',
               'optionPtr', 'optionLen', 'passArg')


def instructions(path):
    text = subprocess.check_output([
        'objdump', '-dw', '-Mintel', '--start-address=' + str(START),
        '--stop-address=' + str(END), str(path.resolve())], text=True)
    result = {}
    for line in text.splitlines():
        fields = line.strip().split('\t')
        if len(fields) >= 3 and re.fullmatch('[0-9a-f]+:', fields[0]):
            a = int(fields[0][:-1], 16)
            require(a not in result, 'duplicate instruction')
            result[a] = bytes.fromhex(fields[1]), fields[2].strip()
    return result


def inspect(elf, main, asm, source, decoded):
    require(sha(main) == MAIN_SHA and sha(asm) == ASM_SHA, 'unexpected main.c or checker.s')
    require(b'strncmp(argv[1], "--jobs=", 7)' in main and
            b'advise_huge(region + ca_w0, ca_nw)' in main, 'C dispatch')
    loads = meta.check_header(elf[:680])

    def read(a, n, flags=5):
        pos = meta.file_offset(loads, a, n, flags)
        require(pos == a - (4096 if flags == 5 else 0), 'file offset')
        return elf[pos:pos+n]

    def relative(a, raw, n):
        return a + len(raw) + int.from_bytes(raw[-n:], 'little', signed=True)

    nxt = START
    jumps, calls = {}, []
    for a, (raw, ins) in decoded.items():
        require(a == nxt and raw == read(a, len(raw)), 'wrong instruction at ' + hex(a))
        nxt += len(raw)
        op = ins.split()[0]
        if op.startswith('j') or op == 'call':
            target = relative(a, raw, 1 if len(raw) == 2 else 4)
            require(target == int(ins.split()[1], 16), 'relative target')
            if op == 'call':
                require(raw[0] == 232 and len(raw) == 5, 'direct call')
                name = one(r'<(\w+)@plt>', ins)
                calls.append((a, name, target, nxt))
            else:
                require(not START <= target < END or target in decoded, 'branch into instruction')
                jumps[a] = target
    require(nxt == END and len(read(START, END-START)) == 598, 'setup interval')
    require(tuple(c[1] for c in calls) == CALLS, 'PLT call order')
    require(calls[0] == (1498306, 'strncmp', 2633280, 1498311), 'first call')
    require(jumps[1498279] == 1499077 and jumps[0x16dcf4] == 1499077, 'usage target')
    require(jumps[0x16dd7d] == 0x16de49 and calls[11][3] == 0x16de49, 'file input join')
    require([a for a in jumps if jumps[a] == END] == [0x16de8d, 0x16dec9], 'jobs predecessors')
    require(jumps[0x16dee9] == jumps[0x16def5] == 0x16dec0, 'advance hint loop')
    require(read(0x16dd14, 5).hex() == '48895c2420' and
            read(0x16de55, 5).hex() == '4889742408' and
            read(0x16de72, 4).hex() == '48890424', 'jobs, length, base stack slots')

    order = one(r'Definition argvText := ([\s\w+():]+)\.', source)
    parts = [' '.join(s.split()) for s in order.split('++')]
    require(tuple(parts[:-1]) == ENTRY_PARTS and parts[-1] == '(B 232 :: cmpDisp)', 'instruction order')
    code = [literal(source, name) for name in ENTRY_PARTS] + [b'\xe8' + literal(source, 'cmpDisp')]
    require(code == [raw for raw, _ in list(decoded.values())[:9]], 'Rocq instructions')
    require(b''.join(code) == read(START, 38), 'first 38 bytes')
    require(relative(1498291, code[5], 4) == 3764, 'prefix address')
    require(literal(source, 'jobsText') == read(3764, 8, 4) == b'--jobs=\0', 'prefix bytes')
    for fragment in ('ArgvAt m b := BytesAt m (site b 1498273) argvText.',
                     'JobsAt m b := BytesAt m (site b 3764) jobsText.',
                     'FileAt f 1494177 argvText', 'FileAt f 3764 jobsText',
                     'if argc d <? 2 then 1499077 else 1498285',
                     'drive callerExecute 9 (State d (site b 1498273)) bits',
                     'callState (compareArgs b (checked d) arg) (site b 1498311)',
                     '(site b 2633280),bits)'):
        require(fragment in source, 'Rocq address or branch ' + fragment)
    for name, (ins, rva, value) in CONSTANTS.items():
        raw, op = decoded[ins]
        require(op.startswith('lea') and relative(ins, raw, 4) == rva, name + ' LEA')
        require(int.from_bytes(read(rva, 8, 4), 'little') == value, name + ' ELF value')
        require((name + ': .quad ' + str(value) + '\n').encode() in asm, name + ' assembly')
    require(sha(elf) == ELF_SHA, 'ELF digest')
    return dict(elf_sha256=sha(elf), main_sha256=sha(main), checker_s_sha256=sha(asm),
                rocq_sha256=sha(source.encode()), interval=[START, END], bytes=END-START,
                interval_sha256=sha(read(START, END-START)), instructions=len(decoded),
                branch_count=len(jumps), calls=calls, branches=jumps, constants=CONSTANTS,
                first_block=read(START, 38).hex(), scope='static startup interval',
                proof_acceptance=False, full_port_complete=False)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--elf', type=Path, required=True)
    parser.add_argument('--upstream', type=Path, default=Path('/workspace/upstream-con-agua'))
    parser.add_argument('--source', type=Path, default=meta.SOURCE.with_name('X64MainArgv.v'))
    args = parser.parse_args()
    data = args.elf.read_bytes()
    require(sha(data) == ELF_SHA, 'unexpected input ELF')
    print(json.dumps(inspect(data, (args.upstream / 'main.c').read_bytes(),
                            (args.upstream / 'checker.s').read_bytes(), args.source.read_text('ascii'),
                            instructions(args.elf)), indent=2, sort_keys=True))
