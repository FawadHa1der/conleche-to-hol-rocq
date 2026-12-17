"""Check the four publication writes and RET against pinned assembly, PIE and block 223."""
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


def check():
    layout = json.loads(pie.read(here.parent / 'x64-whole-layout-v1/layout.json', pie.LAYOUT))
    binary = pie.read(pie.NATIVE / 'recovery/archived-checker-v2.elf', pie.ELF)
    assembly = pie.read(pie.ROOT / 'con-agua-hol-light/artifact/checker.s',
                        layout['assembly_sha256']).decode().splitlines()
    base = layout['text_virtual_address']
    origin = 2125530
    start = layout['text_file_offset'] + origin - base
    image = binary[start:start+118]
    digest = sha256(image).hexdigest()
    pie.need(layout['elf_sha256'] == pie.ELF and layout['overlapping_relocations'] == 0
             and digest == 'c133518960eae109821d5a3b902df51cd0430411b9664b852ffbcf47074e354c',
             'wrong checker or relocation')
    raw = (pie.ROOT / 'rocq/X64RomPublishBytes.v').read_text()
    literal, = re.findall(r'Definition publishOctets : list Z :=\s*\[([0-9;\s]+)\]\.', raw)
    pie.need(image == bytes(map(int, literal.split(';'))), 'Rocq byte list')
    linked = pie.read(pie.NATIVE / 'checker-byte-groups-v1/X64CheckerGroup022.v',
                      'ddc57c1d2085a264fbb75c7da8f30922016c4ce77bac799164b8f54e9ebe8e27').decode()
    chunk = linked.split('Module X64CheckerBytes0223.\n')[1].split('Definition widths')[0]
    table = b''.join(bytes(map(int, row.split(';'))) for row in re.findall(r'map B \[([0-9;]+)\]', chunk))
    pie.need('Definition startAddress : Z := 2124477.' in chunk and 2124477+1053 == origin and
             len(table) == 2126717-2124477 and image == table[1053:1053+118], 'linked block 223')

    def read(name):
        return pie.read(pie.NATIVE / 'x64-whole-layout-v1' / name, layout['tables_sha256'][name])

    def rows(name):
        return (line.split('\t') for line in read(name+'.tsv').decode().splitlines()[1:])

    widths = read('widths.u8')
    offsets = pie.unpack(f'<{len(widths)+1}I', read('offsets.u32le'))
    labels = {row[-1]: (int(row[0]), int(row[1]), base+int(row[3])) for row in rows('labels')}
    instructions = [row for row in rows('instructions') if 111731 <= int(row[1]) <= 111752]
    transfers = [row for row in rows('transfers') if 111723 <= int(row[0]) <= 111744]
    asm = ['movq %rax, 32(%rsp)', 'movq $4294967296, %rax',
           'cmpq 32(%rsp), %rax', 'jbe ca_error']
    for slot, index in ((1, 52), (2, 53), (4, 54)):
        asm.extend([f'movq {8*slot}(%rsp), %rax', 'movq 1120(%r15), %rcx',
                    f'movq %rax, {8*index}(%rcx)'])
    asm.extend(['movq 1120(%r15), %rax', 'movq $1, (%rax)', 'movq $0, %rax',
                'jmp .Lca_intern_reserved_pins_0R', '.Lca_intern_reserved_pins_0Z:',
                'movq $0, %rax', '.Lca_intern_reserved_pins_0R:', 'addq $40, %rsp', 'ret'])
    pie.need(asm == assembly[111730:111752], 'assembly slice')
    actual = [(base+o-origin, w) for o, w in zip(offsets, widths) if w and origin <= base+o < origin+118]
    terms = re.findall(r'Lemma publish_op_(\d+) b : ReservedRow \(afterSort b\) publishOctets (\d+) (\d+) ', raw)
    declared = [(int(i), int(w)) for i, j, w in terms if i == j]
    pie.need(actual == declared and len(actual) == len(terms) == len(instructions) == 20,
             'instruction boundaries')
    out = []
    for (i, w), row in zip(actual, instructions, strict=True):
        k, line, _, lo, hi, encoded, source = row
        op = image[i:i+w]
        pie.need(offsets[int(k)] == int(lo) == origin+i-base and
                 offsets[int(k)+1] == int(hi) == int(lo)+w and widths[int(k)] == w and
                 encoded == op.hex() and source == assembly[int(line)-1], 'instruction ' + k)
        out.append((origin+i, encoded, source))
    pie.need(b''.join(bytes.fromhex(row[1]) for row in out) == image, 'byte coverage')
    edges = [(20, 'jbe', 'ca_error', '0f86', -362009, 1763547),
             (104, 'jmp', '.Lca_intern_reserved_pins_0R', 'eb', 7, origin+113)]
    for row, edge in zip(transfers, edges, strict=True):
        k, pos, kind, label, delta, label_k, ins_k, expected = row
        i, operation, target, prefix, disp, dest = edge
        op = image[i:i+widths[int(k)]]
        code = bytes.fromhex(prefix)
        pie.need(offsets[int(k)] == int(pos) == origin+i-base and operation == kind and label == target
                 and op.startswith(code) and int.from_bytes(op[len(code):], 'little', signed=True)
                 == int(delta) == disp and labels[label][0] == int(label_k) and widths[int(label_k)] == 0
                 and widths[int(ins_k)] > 0 and offsets[int(ins_k)] == offsets[int(label_k)] == int(expected)
                 and labels[target][2] == int(expected)+base == origin+i+len(op)+disp == dest,
                 'relative transfer ' + k)
    pie.need(labels['.Lca_intern_reserved_pins_0Z'][2] == origin+106 and
             labels['ca_f_intern_sort'][2] == origin+118 and out[-1] == (origin+117, 'c3', 'ret'),
             'end labels or RET')
    return dict(elf_sha256=pie.ELF, file_offset=start, start=origin, bytes=len(image), sha256=digest,
                linked_block=223, block_offset=1053, instructions=out, transfers=edges,
                write_indices=[52, 53, 54, 0], skipped_offset=106, guarded_failure_steps=4,
                return_steps=19, checked_execution=False, proof_acceptance=False, full_port_complete=False)


if __name__ == '__main__':
    print(json.dumps(check(), indent=2, sort_keys=True))
