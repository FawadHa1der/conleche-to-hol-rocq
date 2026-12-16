"""Check the ELF call site, buffered entry geometry and finite example schedules."""
from argparse import ArgumentParser
import json
from pathlib import Path

from inspect_x64_main_setup import ELF_SHA, meta, require, sha


FILES = (
    'X64MainStreamFrame', 'X64MainBufferedFrame', 'X64MainRegionFrame',
    'X64MainEntryMemory', 'X64MainBufferedABI', 'X64MainBufferedEntry',
    'AguaLELFBufferedExecution',
)
BIAS = 4194304
SP = 70368744177688
SPAN = 6253472382992


def layout(n, b=BIAS, sp=SP):
    """The three inequalities of Reserve plus separation of the concrete ranges."""
    ip = 2642696 + b
    base = ip + SPAN + n
    require(n >= 0 and b >= 0 and sp + 248 < 1 << 64, 'word range')
    require(ip + 2 * n <= sp and base + SPAN + 24 <= sp, 'reserve')
    require(b + 12400 + 1441908 == b + 1454308 < b + 1500476, 'pins')
    require(b + 1500476 + 1132694 == b + 2633170 <= ip, 'checker text')
    require(ip + n <= base < base + SPAN <= sp - 24 < sp, 'separation')
    return dict(input=ip, input_end=ip+n, region=base, region_end=base+SPAN,
                caller_begin=sp-24, caller_end=sp+8, entry_pc=b+1675062, return_pc=b+1499049)


def schedules():
    """Enumerate every positive read partition through length 12 with capacity two."""
    count = 0
    for n in range(13):
        old = {0: 195, 1: 88, 2: 12, 27: 0, 30: 0, 31: 0}
        data = bytes(range(n))

        def visit(k, cap, state):
            nonlocal count
            require(cap > k, 'read without space')
            if k == n:
                require(all(state[x] == v for x, v in old.items()), 'changed outside payload')
                require(bytes(state[3+i] for i in range(n)) == data, 'wrong payload')
                count += 1
                return
            for end in range(k+1, min(n, cap)+1):
                later = dict(state)
                later.update({3+i: data[i] for i in range(k, end)})
                if end == cap:
                    copied = bytes(later[3+i] for i in range(cap))
                    later.update({3+i: v for i, v in enumerate(copied)})
                visit(end, 2*cap if end == cap else cap, later)
        visit(0, 2, old)
    return count


def inspect(elf, root):
    require(sha(elf) == ELF_SHA, 'ELF digest')
    require(elf[1494948] == 232, 'CALL opcode')
    require(1494948 + 4096 + 5 == 1499049, 'return offset')
    disp = int.from_bytes(elf[1494949:1494953], 'little', signed=True)
    require(1499049 + disp == 1675062, 'CALL target')
    require(int.from_bytes(elf[1493438:1493446], 'little') == SPAN, 'region size')
    require(elf[1495782] == 195, 'RET opcode')
    limit = min((SP-BIAS-2642696)//2, SP-BIAS-2642696-2*SPAN-24)
    for n in [0, 1, 2, 3, 4, 8, 16, 2**32, limit]:
        layout(n)
    return dict(scope='static_entry_layout', proof_acceptance=False, full_port_complete=False,
                elf_sha256=ELF_SHA, demo=layout(2), max_n=limit, schedules=schedules(),
                sources={name: sha((root / (name + '.v')).read_bytes()) for name in FILES})


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--rocq', default=meta.SOURCE.parent, type=Path)
    parser.add_argument('--elf', required=True, type=Path)
    args = parser.parse_args()
    print(json.dumps(inspect(args.elf.read_bytes(), args.rocq), indent=2))
