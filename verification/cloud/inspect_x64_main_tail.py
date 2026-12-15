"""Check the complete 28-byte sequential continuation against the authenticated ELF."""
from argparse import ArgumentParser
import json
from pathlib import Path

from inspect_x64_main_call import meta, one, require, sha


def literal(source, name):
    body = one(r'Definition ' + name + r' := \[(B \d+(?:; B \d+)*)\]\.', source)
    return bytes(int(b[2:]) for b in body.split('; '))


def inspect(elf, loads, moves, tail):
    start = 1499049
    pos = meta.file_offset(loads, start, 28, 5)
    require(pos == 1494953, 'return file offset')
    require(one(r'Definition moves := ([\w +]+)\.', moves) == 'moveValue ++ moveStatus',
            'move order')
    order = one(r'Definition continuation := ([\w +]+)\.', tail).split(' ++ ')
    require(order == ['moves', 'adjust', 'bx', 'r12', 'r13', 'r14', 'r15', 'bp', 'tailJump'],
            'continuation order')
    code = literal(moves, 'moveValue') + literal(moves, 'moveStatus')
    code += b''.join(literal(tail, n) for n in order[1:-1])
    opcode = int(one(r'Definition tailJump := B (\d+) :: jumpDisp\.', tail))
    code += bytes([opcode]) + literal(tail, 'jumpDisp')
    require(len(code) == 28 and code == elf[pos:pos+28], 'continuation bytes')
    dest = start + len(code) + int.from_bytes(code[-4:], 'little', signed=True)
    require(dest == int(one(r'Definition printPC bias := W \((\d+) \+ bias\)\.', tail))
            == 1499808, 'print_verdict address')
    return dict(scope='static_elf_main_tail', elf_sha256=sha(elf),
                moves_sha256=sha(moves.encode()), tail_sha256=sha(tail.encode()),
                return_pc=start, return_offset=pos, print_verdict=dest, continuation=code.hex(),
                proof_acceptance=False, full_port_complete=False)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--elf', type=Path, required=True)
    p.add_argument('--moves', type=Path, default=meta.SOURCE.with_name('X64MainMoves.v'))
    p.add_argument('--tail', type=Path, default=meta.SOURCE.with_name('X64MainTail.v'))
    args = p.parse_args()
    raw = args.elf.read_bytes()
    headers = meta.check_header(meta.extract(raw)['header'])
    print(json.dumps(inspect(raw, headers, args.moves.read_text(encoding='ascii'),
                             args.tail.read_text(encoding='ascii')), indent=2, sort_keys=True))
