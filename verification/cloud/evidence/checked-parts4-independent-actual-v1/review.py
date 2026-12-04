#!/usr/bin/env python3
"""Read-only actual checked4 corroboration with independent raw-term/resource checks."""
import ast
import contextlib
import datetime
import fcntl
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[4]
CLOUD = ROOT / 'verification/cloud'
HERE = Path(__file__).resolve().parent
NATIVE = Path('/workspace/.proof-native')
BUILD = NATIVE / 'hol-linux-checked-parts4-v1'
sys.path.insert(0, str(CLOUD))
sys.dont_write_bytecode = True
import review_hol_checked_parts4 as review
import hol_evidence


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def read(path):
    return json.loads(Path(path).read_text())


pins = {
    CLOUD / 'review_hol_checked_parts4.py': '1324fe0a439fe7f7ac47b3869ddd65bc65de74ec8f34108d028535ba23d2b4a5',
    CLOUD / 'rebuild_hol_checked_parts4_v2.py': 'a4a862274e549beca3668b574b68f229b0678e306f64e00c49b3cafb7fbffcd0',
    CLOUD / 'review_hol_checked_parts56.py': '3f28eaab71b2da9de0885cbedf8ef7ed6145dc6efc83b576875d2a83255377d7',
    CLOUD / 'linux_job.py': 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6',
    CLOUD / 'hol_evidence.py': 'd64aff2e146cdeee8f11af1d85c46eb8d8847d69efbf90264862847a4f12efaa',
    CLOUD / 'evidence/hol-independent-review/decode_foundation_expected.py': 'a030ee8d1d950fbad9b9fbd02ba3f8c1876ae2056ca003e63ad9c40fd84e72d1',
    BUILD / 'checked_parts4-result.json': '9440745dedc549d6c48791f71d4bf20732819e299ae91b6933ae151885477e47',
    BUILD / 'checked_parts4-ledger.json': '9f207d2a7e19e05929d0554216eb75247306d07be7b21044dd7cb910bc73afc0',
    NATIVE / 'hol-linux-checked-parts56-v1/checked_parts56-result.json': 'b55eeb5fc2feee38d27f3228c5a07fb561c489d60ad82556aaa4958a6fa332c5',
    NATIVE / 'hol-linux-checked-parts56-v1/checked_parts56-ledger.json': '1ebc5c6443ce5e47ecd06019677807f7ee23ff5084a8c7cf1226babee54e4afb',
    CLOUD / 'evidence/hol-checked-parts56-v1-review/actual-checked-parts56-review.json': 'ddae3a8a45a67c3e823ca7aaf8dd99272aa5e45625394c7e93115f4bdf3cb5bd',
}
for path, expected_sha in pins.items():
    assert sha(path) == expected_sha, str(path)

with contextlib.ExitStack() as stack:
    for obj, attr in ((subprocess, 'Popen'), (subprocess, 'run'), (fcntl, 'flock'), (review.linux_job, 'run')):
        stack.enter_context(patch.object(obj, attr, side_effect=AssertionError('proof process/runner/lock forbidden')))
    result = read(BUILD / 'checked_parts4-result.json')
    ledger = read(BUILD / 'checked_parts4-ledger.json')
    keys = ('core_build', 'prefix', 'foundation_build', 'checker5_build', 'base32_build', 'base64_build',
            'relational11_build', 'table21_build', 'checked_parts56_build')
    core, prefix, foundation, checker, base32, base64, relational, table, prior = [Path(result[key]) for key in keys]
    previous = read(prior / 'checked_parts56-result.json')
    previous_ledger = read(prior / 'checked_parts56-ledger.json')
    assert previous['commands'][-1]['receipt_sha256'] == review.four.PREDECESSOR_RUNTIME_RECEIPT_SHA
    prior_contract, units, sources, expected, provenance, scopes = review.four.source_contract(CLOUD)
    review.check_boundary(result, core, prefix, foundation, checker, base32, base64, relational, table, prior, scopes)
    assert len(units) == 4 and len(expected) == 9
    for name, path in sources.items():
        assert sha(path) == sha(BUILD / name)
    base = dict(previous['inputs'])
    for path in [Path(review.four.__file__), Path(review.four.checked_review.__file__),
                 prior / 'checked_parts56-result.json', prior / 'checked_parts56-ledger.json',
                 review.four.predecessor_review_path(), *provenance, *sources.values(), *[BUILD / n for n in sources]]:
        base[str(path.resolve())] = sha(path)
    initial = read(BUILD / 'inputs.json')
    assert initial['inputs'] == base and initial['status'] == 'not_passed' and initial['commands'] == []
    for key, value in initial.items():
        if key not in ('inputs', 'status', 'commands'):
            assert result[key] == value
    commands = review.four.checked_parts4_recipe(prefix, core, foundation, checker, base32, base64, relational,
        table, prior, BUILD, read(core / 'bootstrap-result.json'), prior_contract, units, scopes)
    assert len(commands) == len(result['commands']) == 10
    assert [r['seconds'] for r in commands] == [90] * 8 + [30, 720]
    receipts, checked_files, growing = [], {}, dict(base)
    for entry, command in zip(result['commands'], commands):
        assert entry['label'] == command['label'] and entry['command'] == command['command']
        assert entry['cwd'] == str(BUILD) and set(entry['outputs']) == set(command['outputs'])
        receipt = hol_evidence.verify_command(entry, pins[CLOUD / 'linux_job.py'], checked_files)
        assert receipt['inputs'] == growing
        review.check_policy(receipt, command['seconds'])
        growing.update(receipt['outputs'])
        receipts.append(receipt)
    assert result['inputs'] == growing
    hol_evidence.verify_input_chain(receipts, growing)
    assert result['replay_attempt'] == result['commands'][-1]['attempt']
    assert result['objinfo_attempt'] == result['commands'][-2]['attempt']

    # Exact old arrays bind names to the actual source theorem values, not log-only aliases.
    auditor = sources['native_checked_parts4_export_audit.ml']
    bindings = re.findall(r'List\.map \(fun \(name,th\) -> \("([^"\n]+)\." \^ name,th\)\) (\w+)\.(\w+);', auditor.read_text())
    assert [unit for unit, _, _ in bindings] == units
    qualified = []
    for unit, module, array in bindings:
        assert module == unit
        source = sources[unit.lower() + '.ml'].read_text()
        found = re.search(r'let\s+' + re.escape(array) + r'\s*=\s*\[(.*?)\];;', source, re.S)
        assert found
        pairs = re.findall(r'"([^"]+)"\s*,\s*([A-Z][A-Z0-9_]*)', found[1])
        assert all(name == theorem for name, theorem in pairs)
        qualified.extend(unit + '.' + name for name, _ in pairs)
    assert qualified == [row['name'] for row in expected]

    raw_path = Path(result['replay_attempt']) / 'command.log'
    raw_lines = raw_path.read_text().splitlines()
    assert raw_lines[-1] == 'CLOUD_CHECKED_PARTS4_PASS exports=9 axioms=3 definitions=1523 rewrites=34 new_definitions=2'
    assert sum(line.startswith('CLOUD_CHECKED_PARTS4_PASS ') for line in raw_lines) == 1
    assert raw_lines.count(review.four.AUDIT_MARKER) == 1
    exports = [line.removeprefix('[NATIVE CHECKED PARTS4 EXPORT] ').split()
               for line in raw_lines if line.startswith('[NATIVE CHECKED PARTS4 EXPORT] ')]
    assert exports == [[row['name'], row['conclusion_hex']] for row in expected]
    for row in expected:
        assert row['hypotheses'] == []
        assert hashlib.sha256(bytes.fromhex(row['conclusion_hex'])).hexdigest() == row['conclusion_sha256']

    def rows(marker):
        return [line.split('\t')[1:] for line in raw_lines if line.startswith(marker + '\t')]

    assert rows('CLOUD_CHECKED_PARTS4_CLOSED') == [[row['name'], '0', '0'] for row in expected]
    # Only extract the frozen independent Decoder class; never execute its report-writing top level.
    decoder_path = CLOUD / 'evidence/hol-independent-review/decode_foundation_expected.py'
    classes = [node for node in ast.parse(decoder_path.read_text()).body
               if isinstance(node, ast.ClassDef) and node.name == 'Decoder']
    assert len(classes) == 1
    namespace = {}
    exec(compile(ast.Module(body=classes, type_ignores=[]), str(decoder_path), 'exec'), namespace)
    Decoder = namespace['Decoder']
    sys.setrecursionlimit(10000)
    types, constants = {}, {}
    for n, row in enumerate(rows('CLOUD_CHECKED_PARTS4_TYPE')):
        assert len(row) == 3 and row[0] == str(n)
        name = bytes.fromhex(row[1]).decode('ascii')
        assert name not in types and int(row[2]) >= 0
        types[name] = int(row[2])
    for n, row in enumerate(rows('CLOUD_CHECKED_PARTS4_CONSTANT')):
        assert len(row) == 3 and row[0] == str(n)
        name = bytes.fromhex(row[1]).decode('ascii')
        assert name not in constants
        text = bytes.fromhex(row[2]).decode('ascii')
        parser = Decoder(text)
        constants[name] = parser.ty()
        assert parser.i == len(text)

    def check_type(ty):
        if ty[0] == 'var':
            return
        assert ty[0] == 'con' and ty[1] in types and len(ty[2]) == types[ty[1]]
        for arg in ty[2]:
            check_type(arg)

    def instance(schema, actual, subst=None):
        subst = {} if subst is None else subst
        if schema[0] == 'var':
            if schema[1] in subst:
                assert subst[schema[1]] == actual
            else:
                subst[schema[1]] = actual
        else:
            assert actual[:2] == schema[:2] and len(actual[2]) == len(schema[2])
            for left, right in zip(schema[2], actual[2]):
                instance(left, right, subst)

    for ty in constants.values():
        check_type(ty)

    class RegisteredDecoder(Decoder):
        def ty(self):
            ty = super().ty()
            check_type(ty)
            return ty

        def term(self):
            position = self.i
            answer = super().term()
            if self.text[position] == 'c':
                reader = Decoder(self.text[position + 1:])
                name = reader.atom()
                assert name in constants
                instance(constants[name], answer[0])
            return answer

    def decoded_term(encoded, expected_free):
        text = bytes.fromhex(encoded).decode('ascii')
        parser = RegisteredDecoder(text)
        ty, free, _ = parser.term()
        assert parser.i == len(text) and ty == ('con', 'bool', ()) and len(free) == expected_free

    for name, encoded in exports:
        decoded_term(encoded, 0)
    state = {kind: [] for kind in ('AXIOM', 'DEFINITION', 'REWRITE')}
    for kind, index, hypotheses, free, encoded in rows('CLOUD_CHECKED_PARTS4_TERM'):
        assert kind in state and int(index) == len(state[kind]) and hypotheses == '0' and int(free) >= 0
        decoded_term(encoded, int(free))
        state[kind].append((free, encoded))
    assert {k: len(v) for k, v in state.items()} == {'AXIOM': 3, 'DEFINITION': 1523, 'REWRITE': 34}
    old_state = {kind: [] for kind in state}
    for kind, index, hypotheses, free, encoded in rows('CLOUD_CHECKED_PARTS56_TERM'):
        assert kind in old_state and int(index) == len(old_state[kind]) and hypotheses == '0'
        old_state[kind].append((free, encoded))
    assert state['AXIOM'] == old_state['AXIOM'] and state['REWRITE'] == old_state['REWRITE']
    assert state['DEFINITION'][2:] == old_state['DEFINITION']
    for suffix in ('TYPE', 'CONSTANT'):
        assert {tuple(row[1:]) for row in rows('CLOUD_CHECKED_PARTS56_' + suffix)} <= \
               {tuple(row[1:]) for row in rows('CLOUD_CHECKED_PARTS4_' + suffix)}
    # Recursively parse the embedded same-process history without re-running the predecessor disk audit.
    assert review.four.audit_log(raw_path.read_text(), expected, previous_ledger) == ledger
    assert ledger['embedded_checked_parts56'] == previous_ledger

    sample_count, resource_rows = 0, []
    for entry, receipt in zip(result['commands'], receipts):
        attempt = Path(entry['attempt'])
        admission, final = read(attempt / 'admission.json'), read(attempt / 'final-memory.json')
        samples = [json.loads(line) for line in (attempt / 'samples.jsonl').read_text().splitlines()]
        assert admission['effective_headroom_bytes'] >= 8 * 1024 ** 3
        assert receipt['sampled_peak_group_rss_bytes'] == max([0] + [sum(p['rss_bytes'] for p in row['members']) for row in samples])
        assert receipt['minimum_headroom_bytes'] == min([admission['effective_headroom_bytes']] + [row['memory']['effective_headroom_bytes'] for row in samples])
        assert receipt['elapsed_seconds'] <= receipt['policy']['timeout_seconds']
        assert receipt['proof_acceptance'] is False and receipt['full_port_complete'] is False
        cg_start = {row['path']: row for row in admission['cgroups']}
        for memory in [*(row['memory'] for row in samples), final]:
            assert {row['path'] for row in memory['cgroups']} == set(cg_start)
            assert memory['effective_headroom_bytes'] >= 7 * 1024 ** 3
            for cg in memory['cgroups']:
                for event in ('oom', 'oom_kill', 'oom_group_kill'):
                    assert cg['events'].get(event, 0) == cg_start[cg['path']]['events'].get(event, 0)
        for row in samples:
            sample_count += 1
            assert sum(p['rss_bytes'] for p in row['members']) <= 1024 ** 3
            assert all(p['pgrp'] == receipt['leader']['pid'] for p in row['members'])
            assert row['elapsed_seconds'] <= receipt['policy']['timeout_seconds']
        resource_rows.append({'label': entry['label'], 'receipt_sha256': entry['receipt_sha256'],
                              'samples': len(samples), 'elapsed_seconds': receipt['elapsed_seconds'],
                              'sampled_peak_group_rss_bytes': receipt['sampled_peak_group_rss_bytes'],
                              'minimum_headroom_bytes': receipt['minimum_headroom_bytes'],
                              'visible_oom_event_delta_zero': True})

for path, expected_sha in pins.items():
    assert sha(path) == expected_sha, str(path)
for path, expected_sha in growing.items():
    assert sha(Path(path)) == expected_sha, path
report = {
    'schema': 'checked_parts4_independent_actual_review_v1',
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'status': 'actual_checked4_source_receipt_raw9exports_state_and_sampled_resource_corroboration_passed',
    'reviewer': '/root/worker_wait', 'review_script_sha256': sha(Path(__file__)),
    'pins_sha256': {str(path): digest for path, digest in pins.items()},
    'raw_runtime_log_sha256': sha(raw_path), 'command_count': len(receipts),
    'source_hashes': {str(path): sha(path) for path in sources.values()},
    'input_inventory_entries': len(growing), 'checked_file_count': len(checked_files),
    'historical_export_array_bindings': bindings,
    'export_names': [name for name, encoded in exports], 'exact_export_count': len(exports),
    'all_export_and_state_terms_independently_decoded_and_registered_types_checked': True,
    'state_counts': {kind: len(values) for kind, values in state.items()},
    'new_definitions_observed': 2, 'types': len(types), 'constants': len(constants),
    'same_process_complete_checked56_ledger_exactly_preserved': True,
    'ordered_prior_axioms_rewrites_definition_tail_and_registries_preserved': True,
    'new_ten_command_receipt_chain_and_all_inherited_input_bytes_verified': True,
    'predecessor_boundary': 'Actual56 result/ledger/review/timing anchored to accepted hashes; complete new10 chain and every inherited input byte rehashed. Recursive prior disk-command audit is performed separately by the frozen1324 auditor, not repeated here.',
    'resource_samples_independently_checked': sample_count, 'resource_receipts': resource_rows,
    'maximum_sampled_group_rss_bytes': max(row['sampled_peak_group_rss_bytes'] for row in receipts),
    'minimum_headroom_bytes': min(row['minimum_headroom_bytes'] for row in receipts),
    'runtime_elapsed_seconds': receipts[-1]['elapsed_seconds'],
    'resource_scope': 'Sampled summed process-group RSS and visible cgroup events; no allocation reservation, hard per-job cgroup cap or hidden-ancestor observation claim. Cumulative child rusage is not substituted for sampled per-command RSS.',
    'proof_process_or_compiler_invoked_by_reviewer': False, 'proof_lock_taken_by_reviewer': False,
    'proof_acceptance': False, 'port_proof_acceptance': False, 'full_port_complete': False,
    'scope': 'Fresh mathematical prefix210, with exact additional4 units/9exports after206. No registry446 identity, stage2 or end-to-end completion claim.',
}
output = CLOUD / 'hol-checked-parts4-independent-actual-review-v1.json'
with output.open('x') as stream:
    json.dump(report, stream, indent=2, sort_keys=True)
    stream.write('\n')
Path(__file__).chmod(0o444)
print(json.dumps({'report': str(output.relative_to(ROOT)), 'sha256': sha(output),
                  'commands': len(receipts), 'exports': len(exports), 'samples': sample_count,
                  'runtime_seconds': receipts[-1]['elapsed_seconds']}, indent=2))
