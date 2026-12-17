"""Compare the post-front_run test and shared check_a RET to pinned inputs."""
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

# First line, start PC, linked block, block start, next block start, byte width, digest.
PIECES = {
    'decision': (49984, 1844686, 99, 1842600, 1844761, 42,
                 'b59e662b7f883fa089432cc5171279effd98745979e825f03de2c09bd43d1e94',
                 '873d3b84f78fe8ad519017e1c88df9fe46286e3a35e1c1da94b9335344a45e92'),
    'return': (50025, 1844879, 100, 1844761, 1847139, 5,
               '320c1e181a88722034361b5fb85ca5634b27213eec932cd57b111d2bbd90f25b',
               'ffd66b341696b99b1ac56c9bfc8d62dd20a0bb46d02a1cb827b41d1a0991789b'),
}
# Source line, PC relative to piece, encoded width, text, optional branch target.
OPS = {
    'decision': [
        (49984, 0, 5, 'movq %rax, 8(%rsp)', None),
        (49985, 5, 6, 'cmpq $0, 8(%rsp)', None),
        (49986, 11, 2, 'je .Lca_check_a_2222221E', 1844713),
        (49987, 13, 7, 'movq $1, %rax', None),
        (49988, 20, 5, 'jmp .Lca_check_a_0R', 1844879),
        (49989, 25, 2, 'jmp .Lca_check_a_2222221X', 1844713),
        (49992, 27, 4, 'subq $1, %r14', None),
        (49993, 31, 6, 'jb ca_exhausted', 1763538),
        (49994, 37, 5, 'call ca_f_prepare_prelude', 2381729),
    ],
    'return': [(50025, 0, 4, 'addq $56, %rsp', None), (50026, 4, 1, 'ret', None)],
}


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
    def read(name):
        return pie.read(pie.NATIVE / 'x64-whole-layout-v1' / name, layout['tables_sha256'][name])

    widths = read('widths.u8')
    offsets = pie.unpack(f'<{len(widths)+1}I', read('offsets.u32le'))
    labels = {row[-1]: (int(row[1]), base + int(row[3])) for row in
              (line.split('\t') for line in read('labels.tsv').decode().splitlines()[1:])}
    source = HERE if (HERE / 'X64FrontDecisionBytes.v').is_file() else ROOT / 'rocq'
    code = (source / 'X64FrontDecisionBytes.v').read_text()
    bindings = (source / 'X64PrepareRun.v').read_text()
    instructions = {int(row[1]): row for row in
                    (line.split('\t') for line in read('instructions.tsv').decode().splitlines()[1:])
                    if 49983 <= int(row[1]) <= 50026}
    need(assembly[49982] == 'call ca_f_front_run' and
         int(instructions[49983][4]) + base == 1844686 and
         int(instructions[49995][3]) + base == 1844728 and
         labels['.Lca_check_a_2222221E'] == (49990, 1844713) and
         labels['.Lca_check_a_2222221X'] == (49991, 1844713) and
         labels['.Lca_check_a_0R'] == (50024, 1844879), 'control boundaries')
    need(labels['ca_f_prepare_prelude'] == (168730, 2381729) and
         functions[1325] == 'ca_f_prepare_prelude:' and
         fns[1325].startswith('fn prepare_prelude 0 9 ') and
         assembly[168729:168735] == ['ca_f_prepare_prelude:', 'movq %rsp, %rax',
                                     'subq 8(%r15), %rax', 'cmpq $88, %rax', 'jb ca_exhausted',
                                     'subq $80, %rsp'], 'callee')
    need('PrepareBinding b "prepare_prelude" AguaCheckerInlinedFn1325' in bindings and
         'indexed_pc "ca_f_prepare_prelude" 881253 b' in bindings and
         'Definition preparePC b := W (b + 2381729).' in code and
         'Definition returnPC b := W (b + 1844879).' in code and
         'offset (afterFront b) 42 = afterPrepare b' in code, 'binding')
    results = []
    for name, (line, pc, index, first, end, count, digest, group_digest) in PIECES.items():
        linked = pie.read(pie.NATIVE / 'checker-byte-groups-v1' /
                          f'X64CheckerGroup{index//10:03}.v', group_digest).decode()
        chunk = linked.split(f'Module X64CheckerBytes{index:04}.\n')[1].split('Definition widths')[0]
        rows = b''.join(bytes(map(int, row.split(';'))) for row in
                        re.findall(r'map B \[([0-9;]+)\]', chunk))
        need(f'Definition startAddress : Z := {first}.' in chunk
             and rows == text[first-base:end-base], f'linked block {index}')
        block = text[pc-base:pc-base+count]
        off = pc-first
        literal, = re.findall(r'Definition ' + name + r'Octets : list Z :=\s*\[([0-9;\s]+)\]\.', code)
        need(bytes(map(int, literal.split(';'))) == block == rows[off:off+count]
             and sha256(block).hexdigest() == digest
             and f'firstn {count} (skipn {off} (blockBytes X64CheckerBytes{index:04}.linkedBlock)) = map B {name}Octets'
             in code, f'wrong {name} bytes')
        branches = []
        cursor = 0
        for source_line, offset, size, asm, target in OPS[name]:
            k, _, _, pos, stop, encoded, item = instructions[source_line]
            need(offset == cursor and pc + offset == base + int(pos) == base + offsets[int(k)]
                 and size == widths[int(k)] == int(stop) - int(pos)
                 and int(stop) == offsets[int(k)+1] and encoded == block[offset:offset+size].hex()
                 and item == assembly[source_line-1] == asm
                 and f'{name}Octets {offset} {size} ' in code, 'instruction ' + k)
            cursor += size
            if target is not None:
                kind, label = asm.split()
                need(pie.relative_target(pc+offset, block[offset:cursor], kind)
                     == labels[label][1] == target, 'wrong transfer ' + asm)
                branches.append(dict(va=pc+offset, assembly=asm, target=target,
                                     displacement=target-pc-cursor))
        need(cursor == count, 'gap')
        results.append(dict(va=pc, file_offset=file_base+pc-base, sha256=digest, hex=block.hex(),
                            source_line=line, block=index, block_offset=off, transfers=branches))
    return dict(elf_sha256=pie.ELF, assembly_sha256=layout['assembly_sha256'], pieces=results,
                checks='finite byte and source comparisons', checked_execution=False,
                proof_acceptance=False, full_port_complete=False)


if __name__ == '__main__':
    print(json.dumps(check(), indent=2, sort_keys=True))
