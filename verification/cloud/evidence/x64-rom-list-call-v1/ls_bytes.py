"""Cross-check the six-instruction intern_ls call in the pinned ELF and linked block."""
from contextlib import redirect_stdout
from hashlib import sha256
import importlib.util
from io import StringIO
import json
from pathlib import Path
import re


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
    assembly = pie.read(pie.ROOT / 'con-agua-hol-light/artifact/checker.s',
                        layout['assembly_sha256']).decode().splitlines()
    base = layout['text_virtual_address']
    origin = 2125364
    length = 33
    file_offset = layout['text_file_offset'] - base + origin
    block = binary[file_offset:file_offset+length]
    raw = (pie.ROOT / 'rocq/X64RomLsBytes.v').read_text()
    literal, = re.findall(r'Definition lsOctets : list Z :=\s*\[([0-9;\s]+)\]\.', raw)
    pie.need(block == bytes(map(int, literal.split(';'))) and
             sha256(block).hexdigest() == 'ba6b8a014e128f39b61c9760e8d0279956cf5317a9f894eb20659bc7d6e1e89b',
             'wrong call site bytes')
    linked = pie.read(pie.NATIVE / 'checker-byte-groups-v1/X64CheckerGroup022.v',
                      'ddc57c1d2085a264fbb75c7da8f30922016c4ce77bac799164b8f54e9ebe8e27').decode()
    chunk = linked.split('Module X64CheckerBytes0223.\n')[1].split('Definition widths')[0]
    table = b''.join(bytes(map(int, row.split(';'))) for row in re.findall(r'map B \[([0-9;]+)\]', chunk))
    pie.need('Definition startAddress : Z := 2124477.' in chunk and 2124477 + 887 == origin
             and len(table) == 2126717 - 2124477 and table[887:887+length] == block, 'linked chunk')

    def read(name):
        return pie.read(pie.NATIVE / 'x64-whole-layout-v1' / name, layout['tables_sha256'][name])

    widths = read('widths.u8')
    offsets = pie.unpack(f'<{len(widths)+1}I', read('offsets.u32le'))
    labels = {row[-1]: base + int(row[3]) for row in
              (line.split('\t') for line in read('labels.tsv').decode().splitlines()[1:])}
    expected = {base+o-origin: w for o, w in zip(offsets, widths)
                if w and origin <= base+o < origin+length}
    statements = re.findall(r'Lemma ls_op_(\d+) b : LsRow b (\d+) (\d+) ', raw)
    sizes = [(int(at), int(width)) for at, index, width in statements if int(index) == int(at)]
    pie.need(len(sizes) == len(statements) == 6 and sizes == list(expected.items()), 'instruction rows')
    instructions = {at: block[at:at+width] for at, width in sizes}
    pie.need(b''.join(instructions.values()) == block, 'missing instruction')
    asm = ['movq %rax, (%rsp)', 'movq $0, %rdi', 'movq $0, %r8', 'subq $1, %r14',
           'jb ca_exhausted', 'call ca_f_intern_ls']
    pie.need(assembly[111701:111707] == asm, 'assembly slice')
    rows = [line.split('\t') for line in read('instructions.tsv').decode().splitlines()[1:]
            if 111702 <= int(line.split('\t', 2)[1]) <= 111707]
    for j, ((at, op), row) in enumerate(zip(instructions.items(), rows, strict=True)):
        k, line, _, pos, end, encoded, source = row
        pie.need(int(line) == 111702+j and source == asm[j] and encoded == op.hex()
                 and offsets[int(k)] == int(pos) == origin+at-base
                 and int(end) == int(pos)+len(op) == offsets[int(k)+1], 'layout instruction ' + k)
    edges = [(22, 'jb', 'ca_exhausted', -361854, 1763538),
             (28, 'call', 'ca_f_intern_ls', -3932, 2121465)]
    for at, kind, name, disp, target in edges:
        op = instructions[at]
        pie.need(pie.relative_target(origin+at, op, kind) == labels[name] == target
                 and target == origin+at+len(op)+disp, 'transfer target ' + name)
    funcs = [line for line in assembly if line.startswith('ca_f_') and line.endswith(':')]
    pie.need(len(funcs) == 1819 and funcs[821] == 'ca_f_intern_ls:' and
             assembly[110833:110839] == ['ca_f_intern_ls:', 'movq %rsp, %rax', 'subq 8(%r15), %rax',
                                        'cmpq $440, %rax', 'jb ca_exhausted', 'subq $120, %rsp'],
             'callee label or frame')
    pie.need(labels['ca_f_intern_ls'] - base == 620989, 'callee index')
    return dict(elf_sha256=pie.ELF, call_block=origin, return_address=origin+length, file_offset=file_offset,
                instructions=[(origin+at, op.hex(), source)
                              for (at, op), source in zip(instructions.items(), asm, strict=True)],
                transfers=edges, bytes=len(block), sha256=sha256(block).hexdigest(),
                linked_block=223, block_offset=887, callee_index=821, callee_text_offset=620989,
                checked_execution=False, proof_acceptance=False, full_port_complete=False)


if __name__ == '__main__':
    print(json.dumps(check(), indent=2, sort_keys=True))
