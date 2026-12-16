"""Compare the incoming return slot and six PLT return paths with the pinned ELF.

Read-only byte inspection. Neither the ELF nor a proof engine is executed.
The foreign call's actual effects and the incoming return address remain open.
"""
import argparse
import json
from pathlib import Path
import re

import inspect_x64_output as output
import inspect_x64_main_tail as tail
import inspect_x64_print_guard as guard
from inspect_x64_main_call import MAIN_SHA, REASONS, call_bytes, meta, one, read_pinned, require, sha
from rocq_dependencies import uncomment

MAIN = 0x16dc90
BIASED = 4194304
REGS = ('RAX', 'RCX', 'RDX', 'RBX', 'RSP', 'RBP', 'RSI', 'RDI') + tuple(f'R{i}' for i in range(8, 16))
MODULES = ('X64MainTail', 'X64ELFMainCall', 'X64MainMoves', 'X64CallHoare', 'X64PrintGuard',
           'X64OutputBytes', 'X64OutputCalls', 'X64OutputReturn', 'X64MainReturnFrame',
           'X64OutputBoundary', 'X64OutputTagged', 'X64Resident', 'AguaLELFChecker',
           'AguaLELFCallerStack', 'AguaLELFTailImage', 'AguaLSourceOutput', 'AguaLELFPrintRequest')


def read_sources(root):
    return {n: (root / (n+'.v')).read_text(encoding='ascii') for n in MODULES}


def compact(src):
    return ' '.join(uncomment(src).split())


def read(elf, pc, size):
    """All instructions below are inside the same executable PT_LOAD."""
    require(1498064 <= pc < pc+size <= 2633648, 'outside executable segment')
    return elf[pc-4096:pc-4096+size]


def relative(elf, pc, op):
    data = read(elf, pc, len(op)+4)
    require(data.startswith(op), 'opcode at ' + str(pc))
    return pc + len(data) + int.from_bytes(data[-4:], 'little', signed=True)


def registers(elf, pc, push):
    """Decode six consecutive 64-bit PUSH or POP registers including REX.B."""
    items = []
    for _ in range(6):
        high = read(elf, pc, 1) == b'\x41'
        pc += high
        op = read(elf, pc, 1)[0]
        require((op & 0xf8) == (0x50 if push else 0x58), 'save/restore opcode')
        items.append(REGS[(op & 7) + 8*high])
        pc += 1
    return pc, items


def stack(elf, sources):
    """Derive offsets relative to the SP immediately AFTER the checker CALL."""
    pc, pushes = registers(elf, MAIN, True)
    sub = read(elf, pc, 7)
    require(sub[:3] == b'\x48\x81\xec', 'SUB rsp,imm32')
    size = int.from_bytes(sub[3:], 'little', signed=True)
    call = 1499044
    target = relative(elf, call, b'\xe8')
    require(target == 1675062 and read(elf, call, 5) == call_bytes(sources['X64ELFMainCall']),
            'checker CALL')
    require(read(elf, call+5, 6) == bytes.fromhex('4889c74889d6'), 'reply register moves')
    add = read(elf, call+11, 7)
    require(add == b'\x48\x81\xc4' + sub[3:] and size == 328, 'ADD rsp,imm32')
    pc, pops = registers(elf, call+18, False)
    require(pops == pushes[::-1] == ['RBX','R12','R13','R14','R15','RBP'], 'callee saves')
    print_pc = relative(elf, pc, b'\xe9')
    require(print_pc == 1499808 and read(elf, print_pc, 1) == b'\x50', 'tail JMP and PUSH RAX')

    base = int(one(r'Definition stackPointer := Z.to_nat (\d+)\.', sources['AguaLELFChecker']))
    saves = 8 + size
    incoming = saves + 8*len(pops)
    branch = incoming - 8
    foreign = branch - 8
    after = incoming + 8
    require(base+after < 2**64 and base % 16 == 8 and
            all((base+off) % 16 == 8 for off in (incoming, foreign)) and
            all((base+off) % 16 == 0 for off in (8, branch, after)), 'SysV alignment')
    require((saves, incoming, branch, foreign, after) == (336, 384, 376, 368, 392), 'stack arithmetic')
    info = {name: compact(src) for name, src in sources.items()}
    phrases = {
        'X64CallHoare': ['Definition callSP d := sub (regs d RSP) (W 8).'],
        'AguaLELFCallerStack': ['Definition localSP sp := address (sp+8).',
                               ' ++ '.join(f'savedWord (rs {reg})' for reg in pops) + '.'],
        'AguaLELFTailImage': [f'putBuffer (sp+{saves}) save (dmem d)'],
        'X64MainTail': [f'(sp+{saves} <= k < sp+{incoming})%nat', f'let a := W {size} in'],
        'X64Resident': [f'callSP d = address (sp+{foreign})'],
        'X64MainReturnFrame': [
            f'Definition Incoming sp m target := load 8 m (address (sp+{incoming})) = Some (U target).',
            f'if Z.of_nat (sp + {incoming}) <=? U q then m q else None.',
            f'regs branch RSP = address (sp+{branch})',
            'load 8 (dmem old) (regs old RSP) = Some (U (pc resumed))',
            'regs now RSP = add (regs old RSP) (W 8)',
            f'(i < {after-branch})%nat -> dmem now (offset (regs now RSP) i) = '
            'dmem old (offset (regs now RSP) i)',
            f'(i < {output.END-output.START})%nat -> dmem now (offset (site b {output.START}) i) = '
            f'dmem old (offset (site b {output.START}) i)'],
        'AguaLELFPrintRequest': [
            f'stackPointer+{after}', 'Incoming stackPointer (dmem start) target',
            f'Restores {BIASED} called resumed -> LibraryReturn {BIASED} called resumed target',
            'regs e RSP = add (add (regs (machine branch) RSP) (W 8)) (W 8)'],
        'X64OutputReturn': ['load 8 (dmem d) (add (regs d RSP) (W 8)) = Some (U target).'],
    }
    for module, claims in phrases.items():
        for claim in claims:
            require(claim in info[module], 'frame mismatch in ' + module + ' ' + claim)
    return dict(checker_sp=base, main_call=call, main_resume=call+5, main_tail_jump=pc,
                print_entry=print_pc, local_bytes=size, saved_slots={reg:saves+8*i for i,reg in enumerate(pops)},
                incoming_slot=incoming, branch_sp=branch, library_sp=foreign, resumed_sp=branch,
                exit_sp=after, preserved_stack_bytes=after-branch)


def suffix(elf, name, call_pc, destination, resume):
    """Read rel32 CALL, RIP-relative PLT JMP, optional rel32 JMP, status, POP and RET."""
    plt = relative(elf, call_pc, b'\xe8')
    require(plt == destination and call_pc+5 == resume, 'wrong call or resume ' + name)
    slot = relative(elf, plt, b'\xff\x25')
    puts = name in ('Accept','Resource')
    require((plt,slot) == ((2633632,2642560) if puts else (2633456,2642472)), 'wrong slot ' + name)
    jump = name in ('Resource','Ok')
    status_pc = relative(elf, resume, b'\xe9') if jump else resume
    if name == 'Accept':
        require(read(elf, status_pc, 2) == b'\x31\xc0', 'XOR eax,eax')
        status, pop = 0, status_pc+2
    else:
        mov = read(elf, status_pc, 5)
        require(mov[0] == 0xb8, 'MOV eax,imm32')
        status, pop = int.from_bytes(mov[1:], 'little'), status_pc+5
    require(read(elf, pop, 2) == b'\x59\xc3', 'POP rcx and RET')
    require(output.START <= resume <= status_pc < pop < pop+1 < output.END, 'return outside retained code')
    return dict(call_pc=call_pc, plt=plt, slot=slot, resume_pc=resume, loaded_resume_pc=resume+BIASED,
                status_pc=status_pc, status=status, pop_pc=pop, ret_pc=pop+1, steps=3+int(jump))


def routes(elf, sources):
    calls = compact(sources['X64OutputCalls'])
    returns = compact(sources['X64OutputReturn'])
    status = compact(sources['AguaLSourceOutput'])
    names = ['Accept','Resource','Ok','Decline','Reject','Error']
    found = re.findall(r'Lemma run_call(\w+) b d bits : Loaded \(dmem d\) b -> Ready d -> '
                       r'Step b (\d+) d bits (\d+) \(callState d \(site b (\d+)\)\) bits\.', calls)
    require(sorted(label for label, *_ in found) == sorted(names), 'six CALL lemmas')
    paths = {n:suffix(elf, n, int(pc), int(plt), int(ret)) for n,pc,plt,ret in found}
    word = compact(sources['X64OutputBoundary'])
    tagged = compact(sources['X64OutputTagged'])
    values = tuple(paths[n]['status'] for n in names)
    points = tuple(paths[n]['resume_pc'] for n in names)
    require(values == (0,3,3,2,1,3), 'status sequence')
    for key, triple in (('returnPoint',points), ('expectedStatus',values)):
        expr = (f'if accepted (regs d RDI) (regs d RSI) then {triple[0]} '
                f'else if X64Words.eqb (regs d RSI) (W 1) then {triple[1]} '
                f'else if X64Words.eqb (regs d RSI) (W 0) then {triple[2]} ')
        if key == 'returnPoint':
            expr = 'site b (' + expr + 'else resumeAt (tag (regs d RDI)))'
        else:
            expr += (f'else if tag (regs d RDI) =? 2 then {triple[3]} '
                     f'else if tag (regs d RDI) =? 1 then {triple[4]} else {triple[5]}')
        require('Definition '+key+' ' in word and ':= '+expr+'.' in word, key)
    require(f'Definition resumeAt cls := if cls =? 2 then {points[3]} else if cls =? 1 '
            f'then {points[4]} else {points[5]}.' in tagged, 'tagged resume')
    require('Definition statusOf l : Z := match l with | Accept => 0 | Exhausted | Plain _ => 3 '
            '| Failure e => let c := tag (errorCode e) in if c =? 2 then 2 else if c =? 1 '
            'then 1 else 3 end.' in status, 'source status')
    for name, p in paths.items():
        if p['steps'] == 4:
            require(p['status_pc'] == points[-1], 'shared exit')
            require(f"Step b {p['resume_pc']} d bits {p['status_pc']} d bits." in returns, 'jump ' + name)
        else:
            require(f"finish b d {p['resume_pc']} {p['pop_pc']} {p['ret_pc']} target {p['status']} bits"
                    in returns, 'exit ' + name)
    return paths


def check(elf, root, upstream):
    raw = elf.read_bytes()
    sources = read_sources(root)
    loads = meta.check_header(meta.extract(raw)['header'])
    require(meta.file_offset(loads, 1498064, 1135584, 5) == 1493968, 'executable load')
    require(sha((upstream / 'main.c').read_bytes()) == MAIN_SHA, 'wrong source')
    tail.inspect(raw, loads, sources['X64MainMoves'], sources['X64MainTail'])
    guard.inspect(raw, loads, sources['X64PrintGuard'])
    post = output.inspect(raw, loads, sources['X64OutputBytes'], read_pinned(upstream, REASONS))
    frame = stack(raw, sources)
    paths = routes(raw, sources)
    for name, path in paths.items():
        item = post['output_calls']['call'+name]
        require((item['pc'],item['target'],item['return_pc']) ==
                (path['call_pc'],path['plt'],path['resume_pc']), 'post-JE CALL mismatch')
    return dict(scope='static_foreign_return_frame', elf_sha256=sha(raw), main_sha256=MAIN_SHA,
                rocq_sha256={n:sha(s.encode()) for n,s in sources.items()}, frame=frame, paths=paths,
                bias=BIASED, preserved_code_bytes=output.END-output.START,
                proof_acceptance=False, full_port_complete=False)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--elf', type=Path, required=True)
    parser.add_argument('--root', type=Path, default=meta.SOURCE.parent)
    parser.add_argument('--upstream', type=Path, default=Path('/workspace/upstream-con-agua'))
    print(json.dumps(check(**vars(parser.parse_args())), indent=2, sort_keys=True))
