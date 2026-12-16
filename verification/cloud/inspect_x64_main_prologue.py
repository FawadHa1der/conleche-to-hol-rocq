"""Compare the main prologue with the actual ELF, stack slots and setup obligations."""
import argparse
import json
from pathlib import Path

import inspect_x64_main_return as frame
from inspect_x64_main_call import meta, one, require, sha


def inspect(raw, loads, src):
    old = frame.stack(raw, src)
    code = frame.compact(src['X64MainPrologue'])
    start = int(one(r'Definition mainPC bias := W \((\d+) \+ bias\)\.', code))
    stop = int(one(r'Definition setupPC bias := W \((\d+) \+ bias\)\.', code))
    require((start, stop) == (frame.MAIN, frame.MAIN + 17), 'RVA bounds')
    pos = meta.file_offset(loads, start, stop-start, 5)
    require(pos == 1494160, 'main file offset')
    names = one(r'Definition prologue := ([\w +]+)\.', code).split(' ++ ')
    require(names == ['pushBP', 'push15', 'push14', 'push13', 'push12', 'pushBX', 'reserve'],
            'source prologue order')
    buf = b''.join(frame.tail.literal(code, name) for name in names)
    require(buf == raw[pos:pos+17], 'prologue bytes')
    end, pushes = frame.registers(raw, start, True)
    require(end + 7 == stop and list(reversed(pushes)) == list(old['saved_slots']), 'inverse POPs')
    stack = old['incoming_slot']
    slots = []
    for r, op in zip(pushes, names[:-1], strict=True):
        stack -= 8
        require(old['saved_slots'][r] == stack, 'push slot ' + r)
        require(f'{op} _ (sp+{stack})%nat _ {r} bits' in code, 'push proof ' + r)
        slots.append(dict(register=r, offset=stack))
    size = int.from_bytes(buf[-4:], 'little', signed=True)
    require(size == old['local_bytes'] and stack - size == 8, 'local area')
    for name, clause in [
        ('AguaLELFMainPrologue', 'FileAt f 1494160 prologue'),
        ('AguaLELFMainPrologue', 'drive pltExecute 7 (atMain f value d) bits'),
        ('AguaLELFMainPrologue', '(savedWords (regs d))'),
        ('AguaLELFMainSetup', 'stackPointer+336 <= k < stackPointer+392'),
        ('AguaLELFMainSetup', 'TailRun f value input mode (regs d) seed target'),
        ('X64MainPrologue', 'let a := W 328 in let v := sub b a'),
        ('AguaLELFMainSetupWitness', 'Arrived f value input mode after (entry f value input mode (regs d) after target)'),
        ('AguaLELFMainSetupWitness', 'TailRun f value input mode (regs d) after target')]:
        require(clause in frame.compact(src[name]), 'interface mismatch ' + name)
    return dict(scope='static_elf_main_prologue', elf_sha256=sha(raw), file_offset=pos,
                bytes=buf.hex(), main_pc=start, setup_pc=stop, push_slots=slots,
                local_bytes=size, job_count_pc=1498871, setup_execution_proved=False,
                sources_sha256={name:sha(text.encode()) for name,text in src.items()},
                proof_acceptance=False, full_port_complete=False)


def sources(root):
    src = frame.read_sources(root)
    for name in ('X64MainPrologue', 'AguaLELFMainPrologue', 'AguaLELFMainSetup', 'AguaLELFMainSetupWitness'):
        src[name] = (root / (name + '.v')).read_text(encoding='ascii')
    return src


def check(elf, root):
    raw = elf.read_bytes()
    return inspect(raw, meta.check_header(meta.extract(raw)['header']), sources(root))


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--elf', type=Path, required=True)
    p.add_argument('--root', type=Path, default=meta.SOURCE.parent)
    print(json.dumps(check(**vars(p.parse_args())), indent=2, sort_keys=True))
