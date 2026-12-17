"""Check the all-pins call and the load of element 0 from descriptor 118."""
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

GROUP9 = '873d3b84f78fe8ad519017e1c88df9fe46286e3a35e1c1da94b9335344a45e92'
GROUP10 = 'ffd66b341696b99b1ac56c9bfc8d62dd20a0bb46d02a1cb827b41d1a0991789b'
PIECES = {
    'allPins': (49995, 1844728, 99, 1842600, 1844761, 20,
                '984587e5487e54ef3f8461acc3a374f64bd57927c2a7b2b7dbe41d996741d21b', GROUP9),
    'compare': (49999, 1844748, 99, 1842600, 1844761, 13,
                '78c2fd995d9f1771dbc64f5d323e182ef85ab4b215f011f5434934beb2c9a67b', GROUP9),
    'count': (50001, 1844761, 100, 1844761, 1847139, 21,
              'd560550c501468f5030d414cb4cb985b2fb886a1b1f98cf5316d3026df7bb95b', GROUP10),
}
OPS = {
    'allPins': [(49995, 0, 5, 'movq %rax, 16(%rsp)', None),
                (49996, 5, 4, 'subq $1, %r14', None),
                (49997, 9, 6, 'jb ca_exhausted', 1763538),
                (49998, 15, 5, 'call ca_f_intern_all_pins', 2116385)],
    'compare': [(49999, 0, 5, 'movq %rax, 16(%rsp)', None),
                (50000, 5, 8, 'cmpq $0, 2424(%r15)', None)],
    'count': [(50001, 0, 6, 'jbe ca_error', 1763547),
              (50002, 6, 7, 'movq 960(%r15), %rax', None),
              (50003, 13, 3, 'movq (%rax), %rax', None),
              (50004, 16, 5, 'movq %rax, 24(%rsp)', None)],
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
             '(seq (call (2) par_compact ((v 4) (v 0))) '
             '(ret (b add (c 9223372036854775808) (l64 1 (c 130))))' in fns[174], 'staged check_a tail')
    def read(name):
        return pie.read(pie.NATIVE / 'x64-whole-layout-v1' / name, layout['tables_sha256'][name])

    widths = read('widths.u8')
    offsets = pie.unpack(f'<{len(widths)+1}I', read('offsets.u32le'))
    labels = {row[-1]: (int(row[1]), base + int(row[3])) for row in
              (line.split('\t') for line in read('labels.tsv').decode().splitlines()[1:])}
    source = HERE if (HERE / 'X64InstallCountBytes.v').is_file() else ROOT / 'rocq'
    code = (source / 'X64InstallCountBytes.v').read_text() + (ROOT / 'rocq/X64FrontCallBytes.v').read_text()
    bindings = (ROOT / 'rocq/X64FrontRun.v').read_text()
    driver = (source / 'X64DriverAllPins.v').read_text()
    instructions = {int(row[1]): row for row in
                    (line.split('\t') for line in read('instructions.tsv').decode().splitlines()[1:])
                    if 49994 <= int(row[1]) <= 50005}
    need(assembly[49993] == 'call ca_f_prepare_prelude' and
         int(instructions[49994][4]) + base == 1844728 and
         int(instructions[50005][3]) + base == 1844782 and
         assembly[50004] == 'movq $0, %rdi', 'control boundaries')
    need(functions[810] == 'ca_f_intern_all_pins:' and
         fns[810].startswith('fn intern_all_pins 0 ') and
         'NullaryBinding b "intern_all_pins" AguaCheckerInlinedFn0810' in bindings and
         'indexed_pc "ca_f_intern_all_pins" 615909 b' in bindings and
         'Definition allPinsPC b := W (b + 2116385).' in code and
         'Definition countJumpPC b := W (b + 1844761).' in code and
         'Definition installArgsPC b := W (b + 1844782).' in code and
         '(allPins_slice b) (allPins_rows b)' in driver and '(all_pins_binding b)' in driver,
         'all-pins and following binding')
    whole = text[1844728-base:1844782-base]
    need(sha256(whole).hexdigest() == '06499d47c6d87279f5e01e52bbf7bd193905c686b029d86b95cdbf9403e12a58',
         'full sequence')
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
                 and (name == 'allPins' or f'{name}Octets {offset} {size} ' in code), 'instruction ' + k)
            cursor += size
            if target is not None:
                kind, label = asm.split()
                if kind == 'jbe':
                    need(size == 6 and encoded.startswith('0f86'), 'unsigned JBE')
                    dst = pc + cursor + int.from_bytes(block[offset+2:cursor], 'little', signed=True)
                else:
                    dst = pie.relative_target(pc+offset, block[offset:cursor], kind)
                need(dst == labels[label][1] == target, 'wrong transfer ' + asm)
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
