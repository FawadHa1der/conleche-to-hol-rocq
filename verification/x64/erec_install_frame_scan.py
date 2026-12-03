#!/usr/bin/env python3
"""Untrusted source analysis for the EREC preservation proof being drafted.
This scan is not kernel acceptance; the exact closure must be checked in Rocq.
"""
import argparse
import hashlib
import json
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA


def commands(node):
    if isinstance(node, str):
        yield [node]
        return
    yield node
    if node[0] == 'seq':
        yield from commands(node[1])
        yield from commands(node[2])
    elif node[0] == 'if':
        yield from commands(node[2])
        yield from commands(node[3])
    elif node[0] == 'while':
        yield from commands(node[2])


def safe_index(index):
    if index[0] == 'c':
        return int(index[1]) != 129
    return (index[:2] == ['b', 'add'] and index[2][0] == 'c'
            and int(index[2][1]) < 128 and index[3][:2] == ['b', 'and']
            and index[3][3] == ['c', '1'])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert not args.output.exists()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    assert hashlib.sha256(source.read_bytes()).hexdigest() == SOURCE_SHA
    _, functions = read_program(source)
    by_name = {f[0]: (i, f[3]) for i, f in enumerate(functions)}
    roots = ['install_header', 'install_value_guards', 'env_push']
    closures, all_selected = {}, set()
    for root in roots:
        selected, pending = set(), [root]
        while pending:
            name = pending.pop()
            if name in selected:
                continue
            selected.add(name)
            _, body = by_name[name]
            pending += [c[2] for c in commands(body) if c[0] == 'call']
        closures[root] = sorted(selected)
        all_selected |= selected
    entries = {}
    for name in sorted(all_selected):
        index, body = by_name[name]
        calls, stores, unsupported = [], [], []
        for c in commands(body):
            tag = c[0]
            if tag == 'call':
                assert c[2] in all_selected
                calls.append(c[2])
            elif tag == 's64':
                array = int(c[1])
                safe = array != 136 and (array != 1 or safe_index(c[2]))
                stores.append({'statement': c, 'preserves_record_array_and_top': safe})
                if not safe:
                    unsupported.append(c)
            elif tag in ['s64t', 's32t']:
                safe = int(c[1]) not in [1, 136]
                stores.append({'statement': c, 'preserves_record_array_and_top': safe})
                if not safe:
                    unsupported.append(c)
            elif tag not in ['skip', 'set', 's8', 'gset', 'seq', 'if', 'while', 'brk', 'ret', 'abort', 'scan']:
                unsupported.append(c)
        assert not unsupported, (name, unsupported)
        entries[name] = {'function_index': index, 'accepted_source_module': f'AguaCheckerSourcePart{index//32:03d}',
                         'function_name': f'AguaCheckerSourceFn{index:04d}',
                         'parsed_body_sha256': hashlib.sha256(json.dumps(body, separators=(',', ':')).encode()).hexdigest(),
                         'direct_calls': sorted(set(calls)), 'stores': stores}
    report = {'status': 'Unaccepted source analysis only; no Rocq proof or compiler launched',
              'artifact': str(source), 'artifact_sha256': SOURCE_SHA,
              'scan_helper': str(Path(__file__).resolve()),
              'scan_helper_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'roots': roots, 'root_closures': closures, 'total_selected_functions': len(all_selected),
              'selected_functions': entries,
              'intended_projections': ['words(heap)(tier0 136)', 'readWord(heap)(tier0 1)(W 129)'],
              'proof_obligation': 'Prove the array/cell safety checker sound for actual step/exec/invoke; kernel-check the complete selected function closure against the original program, including tier-bit destination bounds.',
              'full_port_complete': False}
    args.output.write_text(json.dumps(report, indent=2) + '\n')
    print('ANALYSIS_ONLY', len(all_selected), {k: len(v) for k, v in closures.items()}, hashlib.sha256(args.output.read_bytes()).hexdigest())


if __name__ == '__main__':
    main()
