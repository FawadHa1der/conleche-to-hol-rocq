"""Check the first vector store and the following fuel paths against the pinned numeric image."""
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
    origin = 2437428
    file_offset = start + origin
    function = binary[file_offset:file_offset+166]
    raw = (pie.ROOT / 'rocq/X64RomNamesBytes.v').read_text()
    literal, = re.findall(r'Definition romNamesBytes : list Z := \[([0-9;\s]+)\]\.', raw)
    pie.need(function == bytes(map(int, literal.split(';'))) and
             sha256(function).hexdigest() == 'e0b6d65d00b55f39b8357a420792176d2e63746c838345f522732da9595bab9c',
             'wrong function bytes')
    linked = pie.read(pie.NATIVE / 'checker-byte-groups-v1/X64CheckerGroup036.v',
                      '7662a56356d6824ef1895ac6a76c99247f1c9c0606d9b579a868707cee1a8922').decode()
    chunk = linked.split('Module X64CheckerBytes0362.\n')[1].split('Definition widths')[0]
    table = b''.join(bytes(map(int, row.split(';'))) for row in re.findall(r'map B \[([0-9;]+)\]', chunk))
    pie.need('Definition startAddress : Z := 2436435.' in chunk and 2436435 + 993 == origin
             and len(table) == 2438512 - 2436435 and table[993:993+166] == function, 'linked chunk')
    layout_dir = pie.NATIVE / 'x64-whole-layout-v1'
    read = lambda p: pie.read(layout_dir / p, layout['tables_sha256'][p])
    widths = read('widths.u8')
    offsets = pie.unpack(f'<{len(widths)+1}I', read('offsets.u32le'))
    labels = {row[-1]: base + int(row[3]) for row in
              (line.split('\t') for line in read('labels.tsv').decode().splitlines()[1:])}
    pie.need(labels['ca_f_rom_names_to'] == origin, 'unexpected entry')
    expected = {base+o-origin: w for o, w in zip(offsets, widths)
                if w and origin+70 <= base+o < origin+154}
    rows = (pie.ROOT / 'rocq/X64RomVectorBytes.v').read_text()
    statements = re.findall(r'Lemma op_(\d+) b : BlockRow vectorBlock b (\d+) (\d+) ', rows)
    sizes = [(int(at), int(width)) for at, index, width in statements if int(index) == 953+int(at)]
    pie.need(len(sizes) == len(statements) == 17 and sizes == list(expected.items()), 'instruction rows')
    instructions = {at: function[at:at+width] for at, width in sizes}
    selected = b''.join(instructions.values())
    pie.need(selected == function[70:154] and
             sha256(selected).hexdigest() == '3b783d8bf80375082f01bbff0280ee9f2df9363300f9194b69c63077415d5129',
             'missing instruction')
    edges = [(96, 'jae', 'ca_error', 1763547), (139, 'jb', 'ca_exhausted', 1763538),
             (149, 'jmp', 'ca_f_rom_names_to', origin)]
    for at, kind, label, target in edges:
        pie.need(pie.relative_target(origin+at, instructions[at], kind) == labels[label] == target,
                 'transfer target ' + label)
    pie.need(instructions[109].hex() == '488904ca', 'store instruction')
    return dict(elf_sha256=pie.ELF, function_address=origin, file_offset=file_offset+70,
                instructions=[(origin+at, op.hex()) for at, op in instructions.items()],
                transfers=edges, bytes=len(selected), sha256=sha256(selected).hexdigest(),
                checked_execution=False, proof_acceptance=False, full_port_complete=False)


if __name__ == '__main__':
    print(json.dumps(check(), indent=2, sort_keys=True))
