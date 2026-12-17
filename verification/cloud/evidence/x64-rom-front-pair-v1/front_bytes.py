"""Compare the three check_a spill/call sites against the pinned ELF and linked checker.
Run with python3 -B. In scratch pass the repository path as first argument.
"""
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else HERE.parents[3]
EVIDENCE = ROOT / 'verification/cloud/evidence'
SPEC = importlib.util.spec_from_file_location(
    'inspect_pie', EVIDENCE / 'agua-worker-nstr-return-v1/inspect_pie.py')
pie = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(pie)

# Row name, function, VA, assembly line, target VA, ordinal, stack guard, frame, hash.
SITES = [
    ('builtin', 'builtin_prelude', 1844646, 49976, 1816399, 128, 48, 24,
     '6250fa736fa8c589f5fbb30edc33411a26af2ca79e24d2249ba8b52953785148'),
    ('front', 'front_run', 1844666, 49980, 1997010, 533, 40, 32,
     '77f5765f7c35a1225df639224dd5830653e82bbe67f3e417d2c8da5c61b53302'),
    ('allPins', 'intern_all_pins', 1844728, 49995, 2116385, 810, 32, 24,
     '984587e5487e54ef3f8461acc3a374f64bd57927c2a7b2b7dbe41d996741d21b'),
]


def check():
    need = pie.need
    layout = json.loads(pie.read(EVIDENCE / 'x64-whole-layout-v1/layout.json', pie.LAYOUT))
    binary = pie.read(pie.NATIVE / 'recovery/archived-checker-v2.elf', pie.ELF)
    artifact = ROOT / 'con-agua-hol-light/artifact'
    assembly = pie.read(artifact / 'checker.s', layout['assembly_sha256']).decode().splitlines()
    functions = [s for s in assembly if s.startswith('ca_f_') and s.endswith(':')]
    base = layout['text_virtual_address']
    file_base = layout['text_file_offset']
    text = binary[file_base:file_base + layout['text_bytes']]
    need(layout['elf_sha256'] == pie.ELF and len(functions) == 1819 and base == 1500476
         and sha256(text).hexdigest() == layout['tables_sha256']['text.bin']
         and layout['overlapping_relocations'] == 0, 'checker identity')
    program = pie.read(artifact / 'staged/checker-inlined.prog',
                       '736a6835419b689a99a17dc51cf8c3982a4a91283e772c9a8377b205059a8f12')
    fns = [s for s in program.decode().splitlines() if s.startswith('fn ')]
    need(len(fns) == 1819 and fns[174].startswith('fn check_a 1 6 ')
         and '(seq (call (2) intern_reserved_pins ()) (seq (call (2) builtin_prelude ()) '
             '(seq (call (1) front_run ()) (seq (if (cmp ne (v 1) (c 0)) (ret (c 1)) skip) '
             '(seq (call (2) prepare_prelude ()) (seq (call (2) intern_all_pins ()) '
             '(seq (set 3 (l64 67 (c 0))) (seq (call (4) install_fold_go ((c 0) (v 3) (c 0))) '
             '(seq (call (2) par_compact ((v 4) (v 0))) ' in fns[174], 'staged check_a tail')
    linked = pie.read(pie.NATIVE / 'checker-byte-groups-v1/X64CheckerGroup009.v',
                      '873d3b84f78fe8ad519017e1c88df9fe46286e3a35e1c1da94b9335344a45e92').decode()
    chunk = linked.split('Module X64CheckerBytes0099.\n')[1].split('Definition widths')[0]
    rows = b''.join(bytes(map(int, row.split(';'))) for row in re.findall(r'map B \[([0-9;]+)\]', chunk))
    need('Definition startAddress : Z := 1842600.' in chunk
         and rows == text[1842600-base:1844761-base], 'linked block 99')

    def read(name):
        return pie.read(pie.NATIVE / 'x64-whole-layout-v1' / name, layout['tables_sha256'][name])

    widths = read('widths.u8')
    offsets = pie.unpack(f'<{len(widths)+1}I', read('offsets.u32le'))
    labels = {row[-1]: (int(row[1]), base + int(row[3])) for row in
              (line.split('\t') for line in read('labels.tsv').decode().splitlines()[1:])}
    source = HERE if (HERE / 'X64FrontCallBytes.v').is_file() else ROOT / 'rocq'
    code = (source / 'X64FrontCallBytes.v').read_text()
    bindings = (source / 'X64FrontRun.v').read_text()
    instructions = {int(row[1]): row for row in
                    (line.split('\t') for line in read('instructions.tsv').decode().splitlines()[1:])
                    if 49975 <= int(row[1]) <= 49998}
    results = []
    for prefix, name, pc, line, target, index, guard, frame, digest in SITES:
        label = 'ca_f_' + name
        start, entry = labels[label]
        need(entry == target and functions[index] == label + ':' and
             fns[index].startswith('fn ' + name + ' 0 ') and
             assembly[start-1:start+5] == [label + ':', 'movq %rsp, %rax', 'subq 8(%r15), %rax',
                                          'cmpq $%d, %%rax' % guard, 'jb ca_exhausted',
                                          'subq $%d, %%rsp' % frame], 'callee ' + name)
        need(f'NullaryBinding b "{name}" AguaCheckerInlinedFn{index:04} ({prefix}PC b)' in bindings
             and f'indexed_pc "{label}" {target-base} b' in bindings
             and f'Definition {prefix}PC b := W (b + {target}).' in code, 'callee binding')
        block = text[pc-base:pc-base+20]
        off = pc-1842600
        literal, = re.findall(r'Definition ' + prefix + r'Octets : list Z :=\s*\[([0-9;\s]+)\]\.', code)
        need(bytes(map(int, literal.split(';'))) == block == rows[off:off+20]
             and sha256(block).hexdigest() == digest
             and f'firstn 20 (skipn {off} (blockBytes X64CheckerBytes0099.linkedBlock)) = map B {prefix}Octets'
             in code, 'wrong call site ' + name)
        asm = ['movq %rax, 16(%rsp)', 'subq $1, %r14', 'jb ca_exhausted', 'call ' + label]
        need(assembly[line-1:line+3] == asm, 'assembly ' + name)
        for j, (offset, size) in enumerate([(0, 5), (5, 4), (9, 6), (15, 5)]):
            k, _, _, pos, end, encoded, item = instructions[line+j]
            need(pc + offset == base + int(pos) == base + offsets[int(k)]
                 and size == widths[int(k)] == int(end) - int(pos)
                 and int(end) == offsets[int(k)+1] and encoded == block[offset:offset+size].hex()
                 and item == asm[j], 'instruction ' + k)
        need(pie.relative_target(pc+9, block[9:15], 'jb') == labels['ca_exhausted'][1] == 1763538
             and pie.relative_target(pc+15, block[15:], 'call') == target, 'wrong transfer ' + name)
        results.append(dict(va=pc, file_offset=file_base+pc-base, sha256=digest, hex=block.hex(),
                            source_line=line, block_offset=off, call=name, target=target,
                            return_pc=pc+20, ordinal=index, frame_bytes=frame, guard_bytes=guard))
    return dict(elf_sha256=pie.ELF, linked_block=99, assembly_sha256=layout['assembly_sha256'],
                exhausted_pc=1763538, calls=results, checked_execution=False,
                proof_acceptance=False, full_port_complete=False)


if __name__ == '__main__':
    print(json.dumps(check(), indent=2, sort_keys=True))
