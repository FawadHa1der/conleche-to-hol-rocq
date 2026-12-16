"""Compare X64MainCalleeSaves and the tail ABI with the pinned ELF, read-only.

When running outside verification/cloud use PYTHONPATH=verification/cloud.
No ELF instruction, compiler or proof engine is executed.
"""
import argparse
import json
from pathlib import Path
import re

import inspect_x64_main_return as frame
from inspect_x64_main_call import meta, one, require, sha

EXTRA = ('X64Memory', 'X64MainCalleeSaves', 'AguaLELFTailABI')


def sources(root):
    return {**frame.read_sources(root),
            **{n: (root / (n + '.v')).read_text(encoding='ascii') for n in EXTRA}}


def inspect(raw, loads, src):
    info = frame.stack(raw, src)
    tail = frame.tail.inspect(raw, loads, src['X64MainMoves'], src['X64MainTail'])
    claims = {n: frame.compact(v) for n, v in src.items()}
    module = claims['X64MainCalleeSaves']
    pairs = one(r'Definition pops : list piece := \[([^]]+)\]\.', module).split('; ')
    pairs = [one(r'^\((R\w+),(\w+)\)$', pair) for pair in pairs]
    regs = list(info['saved_slots'])
    require([r for r, _ in pairs] == regs, 'POP register order vs main prologue')
    require('Definition Nonvolatile (rs : registers) d := ' +
            ' /\\ '.join(f'regs d {r} = rs {r}' for r in regs) + '.' in module,
            'nonvolatile observations')
    require('Definition savedWord v := map (fun i => byteAt i (U v)) (seq 0 8).'
            in claims['AguaLELFCallerStack'], 'saved word encoding')
    require('match j with O=>B v | Datatypes.S j=>byteAt j (v/256) end.'
            in claims['X64Memory'], 'little endian extraction')
    require('(r,_)::rest => savedWord (rs r) ++ stackImage rs rest' in module and
            'setReg (setReg d RSP (offset (regs d RSP) 8)) r (rs r).' in module,
            'stack image or POP update')
    # Check each tuple binds its own exact encoded instruction at its expected PC.
    pc = tail['return_pc'] + 6 + 7
    slots = []
    for r, name in pairs:
        op = frame.tail.literal(claims['X64MainTail'], name)
        offset = meta.file_offset(loads, pc, len(op), 5)
        require(raw[offset:offset+len(op)] == op, 'ELF opcode for ' + r)
        slots.append(dict(reg=r, sp_offset=info['saved_slots'][r], pc=pc,
                          file_offset=offset, opcode=op.hex()))
        pc += len(op)
    require(pc == info['main_tail_jump'], 'end of POP sequence')
    require('BytesAt (dmem d) (address (sp+336)) (savedWords rs)' in module and
            'Nonvolatile rs next /\\ regs next RSP = address (sp+384)' in module,
            'restore_tail interface')
    abi = claims['AguaLELFTailABI']
    for p in ('Nonvolatile rs next', 'regs next RSP = address (stackPointer+384)',
              'U (regs next RSP) mod 16 = 8',
              'load 8 (dmem next) (regs next RSP) = Some (U target)',
              'regs next RDI = regs (machine final) RAX',
              'regs next RSI = regs (machine final) RDX',
              'dmem next = dmem (machine final)',
              'Some (State next (printPC 4194304),rest)'):
        require(p in abi, 'missing ABI observation ' + p)
    return dict(scope='static_elf_main_callee_saves', elf_sha256=sha(raw),
                sources_sha256={n: sha(v.encode()) for n, v in src.items()},
                continuation=tail['continuation'], slots=slots, print_entry=tail['print_verdict'],
                incoming_slot=info['incoming_slot'], checker_sp=info['checker_sp'],
                proof_acceptance=False, full_port_complete=False)


def check(elf, root):
    raw = elf.read_bytes()
    return inspect(raw, meta.check_header(meta.extract(raw)['header']), sources(root))


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--elf', required=True, type=Path)
    p.add_argument('--root', type=Path, default=meta.SOURCE.parent)
    print(json.dumps(check(**vars(p.parse_args())), sort_keys=True, indent=2))
