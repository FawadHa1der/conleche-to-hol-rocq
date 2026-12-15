"""Compare the Linux print_verdict accept test with all five Rocq instruction literals."""
from argparse import ArgumentParser
import json
from pathlib import Path
from inspect_x64_main_tail import literal, meta, one, require, sha


def inspect(elf, loads, source):
    at = 1499808
    pos = meta.file_offset(loads, at, 19, 5)
    require(pos == 1495712, 'unexpected guard file position')
    start = meta.file_offset(loads, 1499049, 778, 5)
    require(start == 1494953 and pos == start + 28 + 731, 'return-to-guard placement')
    order = one(r'Definition guard := ([\w +]+)\.', source).split(' ++ ')
    require(order == ['saveRax', 'acceptImm', 'xorFirst', 'orSecond', 'ifZero'], 'guard order')
    code = b''.join(literal(source, name) for name in order)
    require(code == elf[pos:pos+19], 'guard instructions')
    accept = int(one(r'Definition acceptWord := W (\d+)\.', source))
    require(int.from_bytes(code[3:11], 'little') == accept == 71757147230292, 'accept immediate')
    target, fall = map(int, one(
        r'if accepted x y then W \((\d+) \+ bias\) else W \((\d+) \+ bias\)\.', source))
    require(fall == at + 19 and target == fall + int.from_bytes(code[-1:], 'little', signed=True),
            'guard destinations')
    return dict(scope='static_elf_print_guard', elf_sha256=sha(elf), guard_sha256=sha(source.encode()),
                window_sha256=sha(elf[start:pos+19]), gap_sha256=sha(elf[start+28:pos]),
                guard=code.hex(), accept_word=accept, print_pc=at, accept_pc=target, other_pc=fall,
                proof_acceptance=False, full_port_complete=False)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--elf', type=Path, required=True)
    p.add_argument('--source', type=Path, default=meta.SOURCE.with_name('X64PrintGuard.v'))
    args = p.parse_args()
    raw = args.elf.read_bytes()
    headers = meta.check_header(meta.extract(raw)['header'])
    print(json.dumps(inspect(raw, headers, args.source.read_text(encoding='ascii')),
                     indent=2, sort_keys=True))
