"""Check the eleven successful return instructions against the pinned numeric image."""
from hashlib import sha256
from pathlib import Path
import importlib.util
import json
import re
from contextlib import redirect_stdout
from io import StringIO

here = Path(__file__).resolve().parent
old = here.parent / 'agua-worker-nstr-return-v1'
spec = importlib.util.spec_from_file_location('inspect_pie', old / 'inspect_pie.py')
pie = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pie)


def check():
    with redirect_stdout(StringIO()) as saved:
        pie.main()
    pie.need(saved.getvalue().encode() == (old / 'inspection.json').read_bytes(), 'changed interner')
    layout = json.loads(pie.read(here.parent / 'x64-whole-layout-v1/layout.json', pie.LAYOUT))
    binary = pie.read(pie.NATIVE / 'recovery/archived-checker-v2.elf', pie.ELF)
    start = layout['text_file_offset'] - layout['text_virtual_address']
    reader = 2436475
    raw = (pie.ROOT / 'rocq/X64RomEqBytes.v').read_text()
    arrays = re.findall(r'Definition (\w+Block) := MkBlock (\d+) \[([0-9;\s]+)\]\.', raw)
    pie.need([(n, int(at)) for n, at, _ in arrays] == [('resultBlock', 806), ('releaseBlock', 948)],
             'missing or extra block')
    instructions = []
    for (_, at, octets), sizes in zip(arrays, [(5,10,5,6,5,4,5,5,2), (4,1)], strict=True):
        pc = reader + int(at)
        data = bytes(map(int, octets.split(';')))
        pie.need(len(data) == sum(sizes) and data == binary[start+pc:start+pc+len(data)], 'bytes')
        i = 0
        for size in sizes:
            instructions.append((pc+i, data[i:i+size]))
            i += size
    branch_pc, branch = instructions[3]
    error = branch_pc + len(branch) + int.from_bytes(branch[2:], 'little', signed=True)
    pie.need(branch[:2] == b'\x0f\x86' and error == 1763547, 'error target')
    pc, jump = instructions[8]
    release = pie.relative_target(pc, jump, 'jmp')
    pie.need(release == instructions[9][0] == reader+948, 'common epilogue')
    layout_dir = pie.NATIVE / 'x64-whole-layout-v1'
    read = lambda p: pie.read(layout_dir / p, layout['tables_sha256'][p])
    widths = read('widths.u8')
    offsets = pie.unpack(f'<{len(widths)+1}I', read('offsets.u32le'))
    expected = {layout['text_virtual_address']+o: w for o, w in zip(offsets, widths) if w}
    pie.need(all(expected[pc] == len(op) for pc, op in instructions), 'instruction boundary')
    pie.need(instructions[-2][1].hex() == '4883c470' and instructions[-1][1] == b'\xc3', 'epilogue')
    return dict(elf_sha256=pie.ELF, reader=reader, error=error, release=release,
                instructions=[(pc, op.hex()) for pc, op in instructions],
                bytes=sum(len(op) for _, op in instructions),
                checked_execution=False, proof_acceptance=False, full_port_complete=False)


if __name__ == '__main__':
    print(json.dumps(check(), indent=2, sort_keys=True))
