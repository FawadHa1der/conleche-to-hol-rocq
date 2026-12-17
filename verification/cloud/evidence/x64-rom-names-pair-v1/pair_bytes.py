"""Check the transfer between the two ROM name traversals against the pinned numeric image."""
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
    base = layout['text_virtual_address']
    origin = 2125327
    file_offset = start + origin
    block = binary[file_offset:file_offset+37]
    raw = (pie.ROOT / 'rocq/X64RomPairBytes.v').read_text()
    literal, = re.findall(r'Definition pairOctets : list Z :=\s*\[([0-9;\s]+)\]\.', raw)
    pie.need(block == bytes(map(int, literal.split(';'))) and
             sha256(block).hexdigest() == '5521ca56761d5b2df6ca62a931bbeb660e8cc5e20bddb0990ce0beef472a9d75',
             'wrong call site bytes')
    linked = pie.read(pie.NATIVE / 'checker-byte-groups-v1/X64CheckerGroup022.v',
                      'ddc57c1d2085a264fbb75c7da8f30922016c4ce77bac799164b8f54e9ebe8e27').decode()
    chunk = linked.split('Module X64CheckerBytes0223.\n')[1].split('Definition widths')[0]
    table = b''.join(bytes(map(int, row.split(';'))) for row in re.findall(r'map B \[([0-9;]+)\]', chunk))
    pie.need('Definition startAddress : Z := 2124477.' in chunk and 2124477 + 850 == origin
             and len(table) == 2126717 - 2124477 and table[850:850+37] == block, 'linked chunk')
    layout_dir = pie.NATIVE / 'x64-whole-layout-v1'
    read = lambda p: pie.read(layout_dir / p, layout['tables_sha256'][p])
    widths = read('widths.u8')
    offsets = pie.unpack(f'<{len(widths)+1}I', read('offsets.u32le'))
    labels = {row[-1]: base + int(row[3]) for row in
              (line.split('\t') for line in read('labels.tsv').decode().splitlines()[1:])}
    expected = {base+o-origin: w for o, w in zip(offsets, widths)
                if w and origin <= base+o < origin+37}
    statements = re.findall(r'Lemma op_(\d+) b : PairRow b (\d+) (\d+) ', raw)
    sizes = [(int(at), int(width)) for at, index, width in statements if int(index) == int(at)]
    pie.need(len(sizes) == len(statements) == 7 and sizes == list(expected.items()), 'instruction rows')
    instructions = {at: block[at:at+width] for at, width in sizes}
    pie.need(b''.join(instructions.values()) == block, 'missing instruction')
    edges = [(26, 'jb', 'ca_exhausted', 1763538), (32, 'call', 'ca_f_rom_names_to', 2437428)]
    for at, kind, label, target in edges:
        pie.need(pie.relative_target(origin+at, instructions[at], kind) == labels[label] == target,
                 'transfer target ' + label)
    return dict(elf_sha256=pie.ELF, call_block=origin, return_address=origin+37, file_offset=file_offset,
                instructions=[(origin+at, op.hex()) for at, op in instructions.items()],
                transfers=edges, bytes=len(block), sha256=sha256(block).hexdigest(),
                checked_execution=False, proof_acceptance=False, full_port_complete=False)


if __name__ == '__main__':
    print(json.dumps(check(), indent=2, sort_keys=True))
