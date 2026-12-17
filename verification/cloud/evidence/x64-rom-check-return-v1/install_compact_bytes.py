"""Check two check_a calls and their normal epilogue against the pinned ELF."""
from hashlib import sha256
import json
from pathlib import Path
import re
from struct import unpack
import sys

HERE = Path(__file__).resolve().parent
ROOT = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else HERE.parents[3]
NATIVE = Path('/workspace/.proof-native')
LAYOUT = '46e6a472d87d75571260418841faae783fdea9d8ab85101c6ba00c7346cf2314'
ELF = '1f435d5f40e0648523c830f0c00c7e3c788df4f9b315cf17f76f24965f1fa9a6'
GROUP10 = 'ffd66b341696b99b1ac56c9bfc8d62dd20a0bb46d02a1cb827b41d1a0991789b'
STAGED = '736a6835419b689a99a17dc51cf8c3982a4a91283e772c9a8377b205059a8f12'
PAIR = '34e13b89135190011cd7eebff5e6df59ff17c717170df6509a535019b33de545'
PIECES = {
    'fold': ('X64InstallFoldBytes', 'installArgsPC', 50005, 1844782, 34,
             'a99eb196d3ffbf1307405aad868d80e1be18921f4cebe8ad86389c19bcf69266'),
    'compact': ('X64ParCompactBytes', 'afterFold', 50011, 1844816, 29,
                'e50211dc00181c33825302c90d4f3bcd3ea9185d6d7ef51cf4f67b8e71b49261'),
    'result': ('X64CheckAResultBytes', 'afterCompact', 50017, 1844845, 27,
               'c1c09e26490c7b321e3f6bd8a5ef571faeec792c26d97ec5dbf5236598bcea54'),
    'return': ('X64FrontDecisionBytes', 'returnPC', 50025, 1844879, 5,
               '320c1e181a88722034361b5fb85ca5634b27213eec932cd57b111d2bbd90f25b'),
}
OPS = {
    'fold': [(7, 'movq $0, %rdi'), (5, 'movq 24(%rsp), %r8'), (7, 'movq $0, %r9'),
             (4, 'subq $1, %r14'), (6, 'jb ca_exhausted'), (5, 'call ca_f_install_fold_go')],
    'compact': [(5, 'movq %rax, 32(%rsp)'), (5, 'movq 32(%rsp), %rdi'), (4, 'movq (%rsp), %r8'),
                (4, 'subq $1, %r14'), (6, 'jb ca_exhausted'), (5, 'call ca_f_par_compact')],
    'result': [(5, 'movq %rax, 16(%rsp)'), (10, 'movq $-9223372036854775808, %rax'),
               (7, 'movq 44112(%r15), %rcx'), (3, 'addq %rcx, %rax'), (2, 'jmp .Lca_check_a_0R')],
    'return': [(4, 'addq $56, %rsp'), (1, 'ret')],
}
TARGETS = {
    'ca_exhausted': ('exhaustedPC', 1763538),
    'ca_f_install_fold_go': ('foldPC', 2112690),
    'ca_f_par_compact': ('compactPC', 2338287),
    '.Lca_check_a_0R': ('returnPC', 1844879),
}


def need(condition, message):
    if not condition:
        raise ValueError(message)


def read(path, digest):
    data = path.read_bytes()
    need(sha256(data).hexdigest() == digest, f'wrong SHA-256 for {path}')
    return data


def source(name):
    path = HERE / (name + '.v')
    if not path.is_file():
        path = ROOT / 'rocq' / (name + '.v')
    return path.read_text()


def check():
    layout = json.loads(read(ROOT / 'verification/cloud/evidence/x64-whole-layout-v1/layout.json', LAYOUT))
    binary = read(NATIVE / 'recovery/archived-checker-v2.elf', ELF)
    artifact = ROOT / 'con-agua-hol-light/artifact'
    assembly = read(artifact / 'checker.s', layout['assembly_sha256']).decode().splitlines()
    functions = [s for s in assembly if s.startswith('ca_f_') and s.endswith(':')]
    fns = [s for s in read(artifact / 'staged/checker-inlined.prog', STAGED).decode().splitlines()
           if s.startswith('fn ')]
    base = layout['text_virtual_address']
    file_base = layout['text_file_offset']
    text = binary[file_base:file_base+layout['text_bytes']]
    need(layout['elf_sha256'] == ELF and base == 1500476 and base - file_base == 4096 and
         sha256(text).hexdigest() == layout['tables_sha256']['text.bin'] and
         layout['overlapping_relocations'] == 0, 'checker identity')
    need(len(functions) == len(fns) == 1819 and functions[174] == 'ca_f_check_a:' and
         fns[174].startswith('fn check_a 1 6 ') and
         '(seq (set 3 (l64 67 (c 0))) (seq (call (4) install_fold_go ((c 0) (v 3) (c 0))) '
         '(seq (call (2) par_compact ((v 4) (v 0))) '
         '(ret (b add (c 9223372036854775808) (l64 1 (c 130))))' in fns[174],
         'staged check_a tail')
    for f, index, arity, module in [('install_fold_go', 800, 3, 'X64InstallFoldRun'),
                                     ('par_compact', 1231, 2, 'X64ParCompactRun')]:
        label = 'ca_f_' + f
        dest, target = TARGETS[label]
        binding = source(module)
        need(functions[index] == label+':' and fns[index].startswith(f'fn {f} {arity} ') and
             f'SiblingBinding b "{f}" AguaCheckerInlinedFn{index:04} ({dest} b) {arity}' in binding and
             f'indexed_pc "{label}" {target-base} b' in binding, f'wrong binding for {f}')
    linked = read(NATIVE / 'checker-byte-groups-v1/X64CheckerGroup010.v', GROUP10).decode()
    chunk = linked.split('Module X64CheckerBytes0100.\n')[1].split('Definition widths')[0]
    rows = b''.join(bytes(map(int, row.split(';'))) for row in re.findall(r'map B \[([0-9;]+)\]', chunk))
    start = 1844761
    need(f'Definition startAddress : Z := {start}.' in chunk and
         rows == text[start-base:1847139-base], 'linked block 100')
    need(sha256(text[1844782-base:1844845-base]).hexdigest() == PAIR, 'two call sites')

    def table(name):
        return read(NATIVE / 'x64-whole-layout-v1' / name, layout['tables_sha256'][name])

    widths = table('widths.u8')
    offsets = unpack(f'<{len(widths)+1}I', table('offsets.u32le'))
    labels = {row[-1]: (int(row[1]), base+int(row[3])) for row in
              (line.split('\t') for line in table('labels.tsv').decode().splitlines()[1:])}
    insns = {int(row[1]): row for row in
             (line.split('\t') for line in table('instructions.tsv').decode().splitlines()[1:])
             if 50004 <= int(row[1]) <= 50026}
    code = '\n'.join(source(item[0]) for item in PIECES.values()) + source('X64CheckerCallBytes')
    need('Definition installArgsPC b := W (b + 1844782).' in source('X64InstallCountBytes') and
         'Definition afterFold b := offset (installArgsPC b) 34.' in code and
         'Definition afterCompact b := offset (afterFold b) 29.' in code and
         base+int(insns[50004][4]) == 1844782 and
         base+int(insns[50023][3]) == 1844872 and base+int(insns[50023][4]) == 1844879 and
         assembly[50022] == 'movq $0, %rax', 'entry, both return addresses and skipped row')
    results = []
    for name, (module, address, line, pc, size, digest) in PIECES.items():
        src = source(module)
        off = pc-start
        block = text[pc-base:pc-base+size]
        literal, = re.findall(r'Definition ' + name + r'Octets : list Z :=\s*\[([0-9;\s]+)\]\.', src)
        need(bytes(map(int, literal.split(';'))) == block == rows[off:off+size] and
             sha256(block).hexdigest() == digest and
             f'firstn {size} (skipn {off} (blockBytes X64CheckerBytes0100.linkedBlock)) = map B {name}Octets'
             in src, f'{name} bytes')
        cursor = 0
        transfers = []
        for number, (width, asm) in enumerate(OPS[name], line):
            k, _, _, a, z, encoded, instruction = insns[number]
            op = block[cursor:cursor+width]
            row = f'ReservedRow ({address} b) {name}Octets {cursor} {width} '
            need(assembly[number-1] == instruction == asm and width == widths[int(k)] and
                 pc+cursor == base+int(a) == base+offsets[int(k)] and
                 pc+cursor+width == base+int(z) == base+offsets[int(k)+1] and
                 op.hex() == encoded and row in src, f'instruction {number}')
            kind = asm.split()[0]
            if kind in ('call', 'jb', 'jmp'):
                label = asm.split()[1]
                dest, target = TARGETS[label]
                prefix = bytes.fromhex({'call': 'e8', 'jb': '0f82', 'jmp': 'eb'}[kind])
                displacement = int.from_bytes(op[len(prefix):], 'little', signed=True)
                need(op.startswith(prefix) and pc+cursor+width+displacement == target == labels[label][1]
                     and assembly[labels[label][0]-1] == label+':' and row+f'({dest} b)' in src and
                     f'Definition {dest} b := W (b + {target}).' in code, f'transfer {number}')
                transfers.append(dict(va=pc+cursor, assembly=asm, target=target, displacement=displacement))
            cursor += width
        need(cursor == size, f'instruction gap at {name}')
        results.append(dict(name=name, va=pc, file_offset=file_base+pc-base, block=100, block_offset=off,
                            source_line=line, sha256=digest, hex=block.hex(), transfers=transfers))
    return dict(elf_sha256=ELF, assembly_sha256=layout['assembly_sha256'], pieces=results,
                two_call_sites_sha256=PAIR, checks='finite byte and source comparisons',
                checked_execution=False, proof_acceptance=False, full_port_complete=False)


if __name__ == '__main__':
    print(json.dumps(check(), indent=2, sort_keys=True))
