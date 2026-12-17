"""Check the five prologue instructions against the pinned numeric image."""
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
    pc = 2123443
    chunk = 2122216
    data = binary[start+pc:start+pc+26]
    raw = (pie.ROOT / 'rocq/X64NstrGuardBytes.v').read_text()
    arrays = re.findall(r'Definition guardBytes : list byte := map B \[([0-9;\s]+)\]\.', raw)
    pie.need(len(arrays) == 1 and bytes(map(int, arrays[0].split(';'))) == data, 'literal')
    offsets = [0, 3, 7, 13, 19, 26]
    rows = [data[i:j] for i, j in zip(offsets, offsets[1:])]
    pie.need(rows[:2] == [bytes.fromhex('4889e0'), bytes.fromhex('492b4708')]
             and rows[2][:2] == bytes.fromhex('483d') and rows[4][:3] == bytes.fromhex('4881ec'),
             'stack guard operands')
    guard = int.from_bytes(rows[2][2:], 'little', signed=True)
    reserve = int.from_bytes(rows[4][3:], 'little', signed=True)
    displacement = int.from_bytes(rows[3][2:], 'little', signed=True)
    target = pie.relative_target(pc+13, rows[3], 'jb')
    pie.need((pc-chunk, guard, reserve, displacement, target) ==
             (1227, 408, 128, -359924, 1763538), 'wrong stack or jump constant')
    incoming = 1073741536
    pie.need(incoming >= guard and incoming - reserve == 1073741408, 'guard comparison')
    return dict(entry=pc, chunk=chunk, guard=guard, reserve=reserve, branch_target=target,
                displacement=displacement, guard_sha256=sha256(data).hexdigest(),
                instructions=[x.hex() for x in rows], checked_execution=False,
                proof_acceptance=False, full_port_complete=False)


if __name__ == '__main__':
    print(json.dumps(check(), indent=2, sort_keys=True))
