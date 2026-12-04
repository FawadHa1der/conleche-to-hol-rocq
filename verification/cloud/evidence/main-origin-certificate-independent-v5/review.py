#!/usr/bin/env python3
"""Independent source/fake-fixture review; never access an actual proof prefix."""
import sys
sys.dont_write_bytecode = True
import ast
import contextlib
import datetime
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time
import unittest
from unittest.mock import patch

C = Path(__file__).resolve().parents[2]
E = Path(__file__).resolve().parent
sys.path.insert(0, str(C))

def native_guard(event, args):
    if event in ('open', 'os.listdir', 'os.scandir') and args and isinstance(args[0], (str, bytes)):
        name = os.fsdecode(args[0])
        if Path(name).absolute().is_relative_to('/workspace/.proof-native'):
            raise AssertionError('actual Main/native evidence access forbidden')

sys.addaudithook(native_guard)
import rocq_main_origin_certificate_v5 as candidate
from test_rocq_main_origin_certificate_v5 import CertificateCase, CertificateTests
from test_rocq_main_origin_certificate_v5_topology import TopologyTests

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

freeze = C / 'evidence/main-origin-certificate-source-v5/source-freeze.json'
need(sha(freeze) == '8fdf6f7674aed08b5da925550b3e3926886c8fa3ad6fae82cc5a05dbffeda152', 'freeze changed')
frozen = json.loads(freeze.read_text())
checked = {str(freeze): sha(freeze)}
for row in frozen['files'].values():
    for key in ('path', 'snapshot'):
        need(sha(row[key]) == row['sha256'], 'source/snapshot changed')
        checked[row[key]] = row['sha256']
for row in [frozen['source_diff'], *frozen['preserved_evidence'].values()]:
    need(sha(row['path']) == row['sha256'], 'preserved evidence changed')
    checked[row['path']] = row['sha256']
old = C / 'rocq_main_origin_certificate_v4.py'
need(sha(old) == frozen['baseline_sha256'], 'baseline source changed')
checked[str(old)] = sha(old)

def functions(path):
    return {node.name: node for node in ast.parse(Path(path).read_text()).body if isinstance(node, ast.FunctionDef)}

old_functions = functions(old)
new_functions = functions(C / 'rocq_main_origin_certificate_v5.py')
need(set(old_functions) == set(new_functions), 'function set changed')
changed = [name for name in old_functions if ast.dump(old_functions[name], include_attributes=False) != ast.dump(new_functions[name], include_attributes=False)]
need(set(changed) == {'supported_prefix_topology', 'verify_request', 'verify_certificate', 'issue'}, 'unexpected changed function')
for name in ('verify_request', 'verify_certificate', 'issue'):
    before, after = old_functions[name], new_functions[name]
    before_calls = [n for n in ast.walk(before) if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == 'supported_prefix_topology']
    after_calls = [n for n in ast.walk(after) if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == 'supported_prefix_topology']
    need(len(after_calls) == len(before_calls) + 1, 'old guards removed or extra guards absent')
    tail = after.body[-2]
    need(isinstance(after.body[-1], ast.Return) and isinstance(tail, ast.Expr) and isinstance(tail.value, ast.Call), 'terminal scan position')
    need(isinstance(tail.value.func, ast.Name) and tail.value.func.id == 'supported_prefix_topology' and len(tail.value.args) == 2, 'terminal scan missing anchored keys')
    need(ast.unparse(tail.value.args[1]) == "payload['library_sha256']", 'fresh/unanchored membership baseline')
need(not candidate.CONSUMER_SOURCE.exists(), 'unreviewed future consumer appeared')

observations = []

class IndependentTerminal(unittest.TestCase):
    def case(self):
        tmp = tempfile.TemporaryDirectory(prefix='independent-issuer-v5-')
        self.addCleanup(tmp.cleanup)
        return CertificateCase(Path(tmp.name))

    def attack(self, point, kind):
        c = self.case()
        issued = c.issue() if point == 'validator' else None
        original_code = candidate.code_guard
        original_bindings = candidate.main_audit.Audit.check_bindings
        calls = 0
        armed = False
        inserted = False
        expected_calls = {'gather': 2, 'validator': 4, 'issuer': 9}[point]

        def insert():
            nonlocal inserted
            self.assertFalse(inserted)
            inserted = True
            if kind == 'alias':
                outside = c.base / 'late-unlisted-directory'
                outside.mkdir()
                (outside / 'Unlisted.cmi').write_text('UNLISTED SYNTHETIC LIBRARY\n')
                (c.main.prefix / 'lib/late-directory-alias').symlink_to(outside, target_is_directory=True)
            else:
                relative = {'gather': 'bin/unlisted-late-tool', 'validator': 'lib/UnlistedLate.cmi', 'issuer': 'lib/UnlistedIssued.cmi'}[point]
                (c.main.prefix / relative).write_text('UNLISTED LATE REGULAR SYNTHETIC FILE\n')

        def code():
            nonlocal calls, armed
            original_code()
            calls += 1
            if calls == expected_calls:
                if point == 'validator':
                    armed = True
                else:
                    insert()

        def bindings(audit):
            nonlocal armed
            result = original_bindings(audit)
            if armed:
                armed = False
                insert()
            return result

        expected = 'nested toolchain directory alias' if kind == 'alias' else 'terminal toolchain file membership'
        with patch.object(candidate, 'code_guard', side_effect=code), \
                patch.object(candidate.main_audit.Audit, 'check_bindings', new=bindings), \
                patch.object(candidate, 'CONSUMER_SOURCE', c.consumer):
            with self.assertRaisesRegex(RuntimeError, expected) as caught:
                if point == 'gather':
                    candidate.verify_request(c.request_path, c.request_sha)
                elif point == 'validator':
                    candidate.verify_certificate(Path(issued['certificate']), issued['certificate_sha256'])
                else:
                    candidate.issue(c.request_path, c.request_sha, c.destination)
        self.assertTrue(inserted)
        self.assertEqual(calls, expected_calls)
        if point == 'issuer':
            self.assertTrue((c.destination / 'main-origin-certificate.json').is_file())
        observations.append({'point': point, 'kind': kind, 'hook_code_calls': calls,
                             'rejected': True, 'reason': str(caught.exception),
                             'incomplete_destination_preserved': point == 'issuer'})

    def test_metadata_exact_set_accepts_supported_aliases_and_rejects_deletion(self):
        tmp = tempfile.TemporaryDirectory(prefix='independent-issuer-v5-metadata-')
        self.addCleanup(tmp.cleanup)
        base = Path(tmp.name)
        real = base / 'real'
        (real / 'bin').mkdir(parents=True)
        (real / 'lib').mkdir()
        (real / 'bin/tool').write_text('synthetic only')
        (real / 'lib/file-alias').symlink_to(real / 'bin/tool')
        alias = base / 'prefix-alias'
        alias.symlink_to(real, target_is_directory=True)
        expected = {'bin/tool': '0' * 64, 'lib/file-alias': '1' * 64}
        with patch('builtins.open', side_effect=AssertionError('metadata scan read bytes')), \
                patch('io.open', side_effect=AssertionError('metadata scan read bytes')):
            self.assertEqual(candidate.supported_prefix_topology(alias, expected), set(expected))
            with self.assertRaisesRegex(RuntimeError, 'file membership'):
                candidate.supported_prefix_topology(alias, {'bin/tool': '0' * 64})
        (real / 'lib/file-alias').unlink()
        with patch('builtins.open', side_effect=AssertionError('metadata scan read bytes')), \
                patch('io.open', side_effect=AssertionError('metadata scan read bytes')):
            with self.assertRaisesRegex(RuntimeError, 'file membership'):
                candidate.supported_prefix_topology(alias, expected)

for point in ('gather', 'validator', 'issuer'):
    for kind in ('alias', 'file'):
        def attack(self, point=point, kind=kind):
            self.attack(point, kind)
        setattr(IndependentTerminal, 'test_original_' + point + '_' + kind + '_now_rejected', attack)

base_cases = [
    'test_complete_two_kind_lineage_readonly',
    'test_issue_then_strict_readonly_validation_and_no_resume',
    'test_all_reused_still_binds_complete_main_kernel',
    'test_issuer_only_returns_complete_verifiers_validated_anchor',
    'test_v5_verified_tag_and_rejection_of_v2_certificate_schema',
    'test_old_consumer_filename_rejected_even_with_coherent_fake_review',
]
topology_cases = [
    'test_ordinary_tree_is_metadata_only',
    'test_prefix_ancestor_scan_root_and_regular_file_aliases_are_supported',
    'test_nested_directory_alias_rejected_without_descendant_traversal',
    'test_fifo_and_symlink_to_fifo_rejected_before_bytes',
    'test_immediate_previous_request_schema_is_rejected',
]
suite = unittest.TestSuite(CertificateTests(name) for name in base_cases)
suite.addTests(TopologyTests(name) for name in topology_cases)
suite.addTests(unittest.defaultTestLoader.loadTestsFromTestCase(IndependentTerminal))
started = time.monotonic()
with contextlib.ExitStack() as guards:
    for obj, name in ((subprocess, 'Popen'), (subprocess, 'run'), (os, 'system'), (fcntl, 'flock')):
        guards.enter_context(patch.object(obj, name, side_effect=AssertionError('real process/proof/lock forbidden')))
    guards.enter_context(patch('linux_job.run', side_effect=AssertionError('real proof runner forbidden')))
    with (E / 'tests.log').open('x') as output:
        result = unittest.TextTestRunner(stream=output, verbosity=2).run(suite)
for path, digest in checked.items():
    need(sha(path) == digest, 'source or historical evidence changed during tests')
need(not candidate.CONSUMER_SOURCE.exists(), 'future consumer must remain absent')
report = {'schema': 'main_origin_issuer_v5_independent_fake_review_v1',
          'status': 'pass' if result.wasSuccessful() else 'failed',
          'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
          'tests': result.testsRun, 'elapsed_seconds': time.monotonic() - started,
          'failures': len(result.failures), 'errors': len(result.errors),
          'original_counterexamples_rejected': observations,
          'selected_inherited_cases': base_cases, 'selected_topology_cases': topology_cases,
          'changed_function_asts': changed, 'unchanged_function_asts': len(old_functions) - len(changed),
          'three_terminal_guards_use_anchored_keys': True,
          'all_pre_byte_guards_retained': True, 'source_sha256': checked,
          'script_sha256': sha(__file__), 'log_sha256': sha(E / 'tests.log'),
          'actual_prefix_or_main_evidence_accessed': False, 'actual_certificate_issued': False,
          'actual_consumer_authorization_created': False, 'compiler_or_kernel_executed': False,
          'proof_lock_acquired': False, 'temporary_fake_fixtures_only': True,
          'proof_acceptance': False, 'full_port_complete': False}
with (E / 'results.json').open('x') as output:
    json.dump(report, output, indent=2)
    output.write('\n')
print(json.dumps({k: report[k] for k in ('status', 'tests', 'elapsed_seconds', 'failures', 'errors')}))
raise SystemExit(0 if result.wasSuccessful() else 1)
