"""Compare three consecutive intern_reserved_pins call sites with pinned PIE and linked bytes."""
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import re


here = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('inspect_pie',
                                              here.parent / 'agua-worker-nstr-return-v1/inspect_pie.py')
pie = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pie)

# Site, predecessor, caller slot, VA, assembly line, target VA, function index, guard, frame, SHA.
SITES = [
    ('Zero', 'Ls', 1, 2125397, 111708, 2126408, 833, 272, 48,
     '6883649a2515613d40f41f2c7c5b9dd145eabeff55faf6b421b7baf81c194c4b'),
    ('Succ', 'Zero', 2, 2125438, 111715, 2126058, 832, 328, 56,
     '7b46839c30924c71140301f9f252ee4d2533dc81527d4875dd92e316984b6c12'),
    ('Sort', 'Succ', 3, 2125484, 111723, 2125648, 831, 328, 56,
     'e15d4d99afad0fb9ca7beebf4ec77e6fc4161bb68ab5329ba5c3d9c017f89df4'),
]


def check():
    layout = json.loads(pie.read(here.parent / 'x64-whole-layout-v1/layout.json', pie.LAYOUT))
    binary = pie.read(pie.NATIVE / 'recovery/archived-checker-v2.elf', pie.ELF)
    assembly = pie.read(pie.ROOT / 'con-agua-hol-light/artifact/checker.s',
                        layout['assembly_sha256']).decode().splitlines()
    functions = [s for s in assembly if s.startswith('ca_f_') and s.endswith(':')]
    base = layout['text_virtual_address']
    file_base = layout['text_file_offset']
    text = binary[file_base:file_base + layout['text_bytes']]
    pie.need(layout['elf_sha256'] == pie.ELF and len(functions) == 1819 and base == 1500476
             and sha256(text).hexdigest() == layout['tables_sha256']['text.bin']
             and layout['overlapping_relocations'] == 0, 'wrong checker or relocation')
    linked = pie.read(pie.NATIVE / 'checker-byte-groups-v1/X64CheckerGroup022.v',
                      'ddc57c1d2085a264fbb75c7da8f30922016c4ce77bac799164b8f54e9ebe8e27').decode()
    chunk = linked.split('Module X64CheckerBytes0223.\n')[1].split('Definition widths')[0]
    table = b''.join(bytes(map(int, row.split(';'))) for row in re.findall(r'map B \[([0-9;]+)\]', chunk))
    pie.need('Definition startAddress : Z := 2124477.' in chunk and
             table == text[2124477-base:2126717-base], 'linked block 223')

    def read(name):
        return pie.read(pie.NATIVE / 'x64-whole-layout-v1' / name, layout['tables_sha256'][name])

    def rows(name):
        return (line.split('\t') for line in read(name + '.tsv').decode().splitlines()[1:])

    widths = read('widths.u8')
    offsets = pie.unpack(f'<{len(widths)+1}I', read('offsets.u32le'))
    labels = {row[-1]: (int(row[0]), int(row[1]), base+int(row[3])) for row in rows('labels')}
    instructions = {int(row[1]): row for row in rows('instructions') if 111708 <= int(row[1]) <= 111730}
    transfers = {int(row[0]): row for row in rows('transfers') if 111700 <= int(row[0]) <= 111722}
    out = []
    for title, prior, slot, start, line, dest, index, limit, frame, digest in SITES:
        name = title.lower()
        label = 'ca_f_intern_' + name
        asm = [f'movq %rax, {8*slot}(%rsp)', 'movq $4294967296, %rax',
               f'cmpq {8*slot}(%rsp), %rax', 'jbe ca_error']
        if slot > 1:
            asm.append(f'movq {8*slot}(%rsp), %rdi')
        asm.extend(['subq $1, %r14', 'jb ca_exhausted', 'call ' + label])
        size = 41 if slot == 1 else 46
        image = text[start-base:start+size-base]
        at = start - 2124477
        raw = (pie.ROOT / f'rocq/X64Rom{title}Bytes.v').read_text()
        literal, = re.findall(rf'Definition {name}Octets : list Z :=\s*\[([0-9;\s]+)\]\.', raw)
        pie.need(image == bytes(map(int, literal.split(';'))) == table[at:at+size] and
                 sha256(image).hexdigest() == digest, 'wrong slice ' + name)
        actual = [(base+o-start, w) for o, w in zip(offsets, widths) if w and start <= base+o < start+size]
        terms = re.findall(rf'Lemma {name}_op_(\d+) b : ReservedRow \(after{prior} b\) {name}Octets (\d+) (\d+) ', raw)
        declared = [(int(i), int(w)) for i, j, w in terms if i == j]
        pie.need(actual == declared and len(actual) == len(terms) == len(asm), 'instruction row ' + name)
        trace, edges = [], []
        for k, ((i, width), source) in enumerate(zip(actual, asm, strict=True)):
            idx, _, _, lo, hi, encoded, statement = instructions[line+k]
            pos = int(idx)
            op = image[i:i+width]
            pie.need(offsets[pos] == int(lo) == start+i-base and
                     offsets[pos+1] == int(hi) == int(lo)+width and widths[pos] == width and
                     encoded == op.hex() and statement == source == assembly[line+k-1],
                     'instruction ' + idx)
            trace.append((start+i, encoded, source))
            if pos not in transfers:
                continue
            _, loc, kind, target, disp, label_k, ins_k, expected = transfers[pos]
            expected_va = {'jbe': 1763547, 'jb': 1763538, 'call': dest}[kind]
            opcode = {'jbe': b'\x0f\x86', 'jb': b'\x0f\x82', 'call': b'\xe8'}[kind]
            delta = int.from_bytes(op[-4:], 'little', signed=True)
            pie.need(op == opcode + op[-4:] and delta == int(disp) and
                     kind+' '+target == source and int(loc) == int(lo) and
                     labels[target][0] == int(label_k) and widths[int(label_k)] == 0 and
                     widths[int(ins_k)] > 0 and offsets[int(ins_k)] == offsets[int(label_k)] == int(expected)
                     and labels[target][2] == int(expected)+base == start+i+width+delta == expected_va,
                     'relative transfer ' + idx)
            edges.append((i, kind, target, delta, expected_va))
        pie.need([edge[1] for edge in edges] == ['jbe', 'jb', 'call'], 'transfer set ' + name)
        callee = labels[label][1]-1
        pie.need(functions[index] == label+':' and assembly[callee:callee+6] ==
                 [label+':', 'movq %rsp, %rax', 'subq 8(%r15), %rax', 'cmpq $%d, %%rax' % limit,
                  'jb ca_exhausted', 'subq $%d, %%rsp' % frame], 'callee frame ' + name)
        if slot > 1:
            pie.need(assembly[callee+6] == 'movq %rdi, (%rsp)', 'unary argument')
        out.append(dict(callee=label, function_index=index, stack_guard=limit, frame_bytes=frame,
                        return_address=start+size, file_offset=file_base+start-base, sha256=digest,
                        block_offset=at, linked_block=223, bytes=size, instructions=trace, transfers=edges))
    pie.need(len(instructions) == 23 and len(transfers) == 9, 'coverage')
    return dict(elf_sha256=pie.ELF, sites=out, checked_execution=False,
                proof_acceptance=False, full_port_complete=False)


if __name__ == '__main__':
    print(json.dumps(check(), indent=2, sort_keys=True))
