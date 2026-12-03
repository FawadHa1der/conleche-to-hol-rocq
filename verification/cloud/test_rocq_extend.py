#!/usr/bin/env python3
"""Synthetic provenance/reuse regressions. Never execute a proof tool.

Fixtures intentionally contain fake tool bytes and fake objects. All reside in
temporary directories; success-shaped fixtures are not real execution evidence.
"""
import copy
import hashlib
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from unittest.mock import patch

import rocq_extend as extension

def put(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2) + '\n')

def sha(path):
    return extension.digest(path)

GOOD_SUMMARY = 'CONTEXT SUMMARY\n' + '\n'.join('* ' + c + ' <none>' for c in extension.fresh.CATEGORIES)

class Fixture:
    def __init__(self, base):
        self.base = base
        self.prefix = base / 'prefix'
        self.origin = base / 'origin'
        self.origin.mkdir()
        for path in extension.runtime_paths(self.prefix).values():
            Path(path).mkdir(parents=True, exist_ok=True)
        (self.prefix / 'bin').mkdir()
        self.tools = {n: self.prefix / 'bin' / n for n in ('coqc', 'coqchk', 'coqdep', 'ocamlc')}
        for name, path in self.tools.items():
            path.write_text('SYNTHETIC FIXTURE; NEVER EXECUTED: ' + name)
        self.plan = {'order': ['FixtureA', 'FixtureB'], 'targets': ['FixtureB'], 'modules': {}}
        for name, imports in [('FixtureA', []), ('FixtureB', ['FixtureA'])]:
            source = self.origin / (name + '.v')
            source.write_text('(* synthetic source, not compiled: ' + name + ' *)\n')
            (self.origin / (name + '.vo')).write_text('SYNTHETIC OBJECT; NOT A PROOF: ' + name)
            self.plan['modules'][name] = {'path': str(source), 'sha256': sha(source), 'imports': imports}
        put(self.origin / 'source-plan.json', self.plan)
        self.pinpath = base / 'origin-source-pins.json'
        put(self.pinpath, {n: e['sha256'] for n, e in self.plan['modules'].items()})
        self.identity = {'plan_sha256': sha(self.origin / 'source-plan.json'),
            'source_provenance': extension.fresh.source_provenance(self.plan['modules'], self.pinpath),
            'tool_sha256': {n: sha(p) for n, p in self.tools.items()},
            'library_sha256': extension.fresh.libraries(self.prefix),
            'runner_sha256': extension.FROZEN['linux_job.py'], 'driver_sha256': extension.FROZEN['rocq_fresh.py'],
            'dependency_helper_sha256': extension.FROZEN['rocq_dependencies.py'],
            'runtime': extension.runtime_paths(self.prefix), 'full_port_complete': False, 'proof_acceptance': False}
        put(self.origin / 'identity.json', self.identity)
        self.identitysha = sha(self.origin / 'identity.json')
        self.number = 0
        for name, flag, output in [('coqc', '--version', 'The Rocq Prover, version 9.2.0\ncompiled with OCaml 5.4.1\n'),
                                   ('ocamlc', '-version', '5.4.1\n'),
                                   ('coqc', '-where', str(self.prefix / 'lib/coq') + '\n')]:
            self.receipt([str(self.tools[name]), flag], self.origin, [], [], output)
        dep_inputs = [self.origin / (n + '.v') for n in self.plan['order']]
        command = [str(self.tools['coqdep']), '-sort', '-R', '.', 'ConLeche'] + [n + '.v' for n in self.plan['order']]
        _, ref = self.receipt(command, self.origin, dep_inputs, [], 'FixtureA.v FixtureB.v\n')
        put(self.origin / 'coqdep.json', {'order': self.plan['order'], **ref})
        command = [str(self.tools['coqdep']), '-R', '.', 'ConLeche'] + [n + '.v' for n in self.plan['order']]
        _, ref = self.receipt(command, self.origin, dep_inputs, [], 'FixtureA.vo: FixtureA.v\nFixtureB.vo: FixtureB.v FixtureA.vo\n')
        put(self.origin / 'dependency-adjacency-abcd.json', {'imports': {n: e['imports'] for n, e in self.plan['modules'].items()}, **ref})
        for n in self.plan['order']:
            source, obj = self.origin / (n + '.v'), self.origin / (n + '.vo')
            inputs = [source] + [self.origin / (d + '.vo') for d in self.plan['modules'][n]['imports']]
            command = [str(self.tools['coqc']), '-q', '-R', '.', 'ConLeche', n + '.v']
            _, ref = self.receipt(command, self.origin, inputs, [obj], '')
            put(self.origin / 'compiled' / (n + '.json'), {'source_sha256': sha(source), 'object_sha256': sha(obj), **ref})
        command = [str(self.tools['coqchk']), '-silent', '-o', '-R', '.', 'ConLeche', 'ConLeche.FixtureB']
        inputs = [self.origin / (n + ext) for n in self.plan['order'] for ext in ('.v', '.vo')]
        _, ref = self.receipt(command, self.origin, inputs, [], GOOD_SUMMARY)
        self.resultpath = self.origin / 'kernel-result-abcd.json'
        self.result = {'targets': ['FixtureB'], 'source_modules_built': 2, 'recursive_kernel_checked': True,
            'dependency_helper_sha256': extension.FROZEN['rocq_dependencies.py'],
            'assumption_categories': {c: 'empty' for c in extension.fresh.CATEGORIES},
            'proof_acceptance': False, 'full_port_complete': False, **ref}
        put(self.resultpath, self.result)
        self.resultsha = sha(self.resultpath)

    def receipt(self, command, cwd, inputs, outputs, log):
        self.number += 1
        attempt = cwd / 'evidence' / ('synthetic-%04d' % self.number)
        attempt.mkdir(parents=True)
        record = {'status': 'command_passed_not_proof_accepted', 'exit_code': 0, 'failure': None,
            'runner_sha256': extension.FROZEN['linux_job.py'], 'command': command, 'cwd': str(cwd),
            'inputs': {str(p.resolve()): sha(p) for p in inputs},
            'outputs': {str(p.resolve()): sha(p) for p in outputs}, 'expected_outputs': [str(p.resolve()) for p in outputs],
            'executable': {'path': str(Path(command[0]).resolve()), 'sha256': sha(command[0])},
            'proof_acceptance': False, 'full_port_complete': False,
            'policy': {'synthetic_fixture_only': True}}
        put(attempt / 'request.json', record)
        (attempt / 'command.log').write_text(log)
        for filename in ('admission.json', 'final-memory.json', 'samples.jsonl'):
            (attempt / filename).write_text('SYNTHETIC FIXTURE; NO ACTUAL EXECUTION\n')
        record['evidence_files'] = {p.name: sha(p) for p in attempt.iterdir()}
        put(attempt / 'receipt.json', record)
        return attempt, extension.receipt_ref(attempt / 'receipt.json')

    def verify(self):
        return extension.verify_origin(self.resultpath, self.resultsha, self.prefix, self.identitysha)

    def rehash_linked_receipt(self, link_path, mutate=None):
        """Internal fixture consistency does not legitimize a bad proof claim."""
        link = extension.read(link_path)
        path = Path(link['receipt'])
        row = extension.read(path)
        if mutate:
            mutate(row)
        request = extension.read(path.with_name('request.json'))
        for key in ('command', 'cwd', 'executable', 'inputs', 'expected_outputs', 'runner_sha256', 'policy'):
            request[key] = row[key]
        put(path.with_name('request.json'), request)
        row['evidence_files'] = {name: sha(path.with_name(name)) for name in row['evidence_files']}
        put(path, row)
        link['receipt_sha256'] = sha(path)
        put(link_path, link)
        if link_path == self.resultpath:
            self.result, self.resultsha = link, sha(link_path)

class OriginTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix='synthetic-rocq-extension-')
        self.fixture = Fixture(Path(self.tmp.name))

    def tearDown(self):
        self.tmp.cleanup()

    def test_complete_origin_chain(self):
        checked = self.fixture.verify()
        self.assertEqual(set(checked['modules']), {'FixtureA', 'FixtureB'})
        self.assertEqual(extension.select_reuse(checked['modules'], self.fixture.plan), {'FixtureA', 'FixtureB'})

    def test_changed_staged_source(self):
        (self.fixture.origin / 'FixtureA.v').write_text('changed source')
        with self.assertRaises(RuntimeError): self.fixture.verify()

    def test_changed_object(self):
        (self.fixture.origin / 'FixtureA.vo').write_text('changed object')
        with self.assertRaises(RuntimeError): self.fixture.verify()

    def test_changed_driver_identity(self):
        self.fixture.identity['driver_sha256'] = '0' * 64
        put(self.fixture.origin / 'identity.json', self.fixture.identity)
        with self.assertRaises(RuntimeError): self.fixture.verify()

    def test_legacy_missing_helper_identity_refused(self):
        del self.fixture.identity['dependency_helper_sha256']
        put(self.fixture.origin / 'identity.json', self.fixture.identity)
        with self.assertRaises(RuntimeError): self.fixture.verify()

    def test_added_toolchain_file_refused(self):
        (self.fixture.prefix / 'lib/added').write_text('new library')
        with self.assertRaisesRegex(RuntimeError, 'inventory'): self.fixture.verify()

    def test_changed_toolchain_file_refused(self):
        self.fixture.tools['coqc'].write_text('changed tool')
        with self.assertRaisesRegex(RuntimeError, 'inventory'): self.fixture.verify()

    def test_self_consistent_changed_identity_and_inventory_refused_by_reviewed_anchor(self):
        (self.fixture.prefix / 'lib/added').write_text('new library after reviewed origin')
        self.fixture.identity['library_sha256'] = extension.fresh.libraries(self.fixture.prefix)
        put(self.fixture.origin / 'identity.json', self.fixture.identity)
        with self.assertRaisesRegex(RuntimeError, 'changed evidence/artifact'):
            self.fixture.verify()

    def test_missing_compile_receipt_refused(self):
        marker = extension.read(self.fixture.origin / 'compiled/FixtureB.json')
        Path(marker['receipt']).unlink()
        with self.assertRaises((RuntimeError, FileNotFoundError)): self.fixture.verify()

    def test_changed_raw_log_refused(self):
        path = Path(self.fixture.result['receipt']).with_name('command.log')
        path.write_text(GOOD_SUMMARY + '\n* Axioms: dangerous\n')
        with self.assertRaises(RuntimeError): self.fixture.verify()

    def test_missing_adjacency_refused(self):
        (self.fixture.origin / 'dependency-adjacency-abcd.json').unlink()
        with self.assertRaisesRegex(RuntimeError, 'adjacency missing'): self.fixture.verify()

    def test_changed_dependency_claim_refused(self):
        path = self.fixture.origin / 'dependency-adjacency-abcd.json'
        row = extension.read(path)
        row['imports']['FixtureB'] = []
        put(path, row)
        with self.assertRaisesRegex(RuntimeError, 'adjacency differs'): self.fixture.verify()

    def test_unchecked_origin_module_refused(self):
        plan = copy.deepcopy(self.fixture.plan)
        plan['targets'] = ['FixtureA']
        with self.assertRaisesRegex(RuntimeError, 'outside the kernel target closure'): extension.validate_plan(plan)

    def test_changed_kernel_result_sha_refused(self):
        self.fixture.result['targets'] = ['FixtureA']
        put(self.fixture.resultpath, self.fixture.result)
        with self.assertRaises(RuntimeError): self.fixture.verify()

    def test_empty_explicit_result_hash_refused(self):
        with self.assertRaisesRegex(RuntimeError, 'complete lowercase digest'):
            extension.verify_origin(self.fixture.resultpath, '', self.fixture.prefix, self.fixture.identitysha)

    def test_empty_explicit_identity_hash_refused(self):
        with self.assertRaisesRegex(RuntimeError, 'complete lowercase digest'):
            extension.verify_origin(self.fixture.resultpath, self.fixture.resultsha, self.fixture.prefix, '')

    def test_api_cannot_replace_explicit_anchors_with_none(self):
        for result_hash, identity_hash in ((None, self.fixture.identitysha), (self.fixture.resultsha, None)):
            with self.assertRaisesRegex(RuntimeError, 'complete lowercase digest'):
                extension.verify_origin(self.fixture.resultpath, result_hash, self.fixture.prefix, identity_hash)

    def test_source_pin_change_refused(self):
        pins = extension.read(self.fixture.pinpath)
        pins['FixtureA'] = '0' * 64
        put(self.fixture.pinpath, pins)
        with self.assertRaises(RuntimeError): self.fixture.verify()

    def test_request_receipt_mismatch_refused(self):
        marker_path = self.fixture.origin / 'compiled/FixtureB.json'
        marker = extension.read(marker_path)
        receipt_path = Path(marker['receipt'])
        row = extension.read(receipt_path)
        request_path = receipt_path.with_name('request.json')
        request = extension.read(request_path)
        request['inputs'] = {}
        put(request_path, request)
        row['evidence_files']['request.json'] = sha(request_path)
        put(receipt_path, row)
        marker['receipt_sha256'] = sha(receipt_path)
        put(marker_path, marker)
        with self.assertRaisesRegex(RuntimeError, 'request and receipt differ'): self.fixture.verify()

    def test_failure_field_refused_despite_success_status(self):
        marker_path = self.fixture.origin / 'compiled/FixtureB.json'
        marker = extension.read(marker_path)
        receipt_path = Path(marker['receipt'])
        row = extension.read(receipt_path)
        row['failure'] = 'synthetic monitor failure'
        put(receipt_path, row)
        marker['receipt_sha256'] = sha(receipt_path)
        put(marker_path, marker)
        with self.assertRaisesRegex(RuntimeError, 'linkage mismatch'): self.fixture.verify()

    def test_internally_rehashed_missing_compile_prerequisite_refused(self):
        path = self.fixture.origin / 'compiled/FixtureB.json'
        def drop_dependency(row):
            del row['inputs'][str(self.fixture.origin / 'FixtureA.vo')]
        self.fixture.rehash_linked_receipt(path, drop_dependency)
        with self.assertRaisesRegex(RuntimeError, 'linkage mismatch'): self.fixture.verify()

    def test_internally_rehashed_nonempty_kernel_assumptions_refused(self):
        log = Path(self.fixture.result['receipt']).with_name('command.log')
        log.write_text(GOOD_SUMMARY.replace('Axioms: <none>', 'Axioms: SyntheticBadAxiom'))
        self.fixture.rehash_linked_receipt(self.fixture.resultpath)
        with self.assertRaisesRegex(RuntimeError, 'assumption category'): self.fixture.verify()

    def test_changed_parent_invalidates_all_transitive_dependents(self):
        modules = self.fixture.verify()['modules']
        plan = copy.deepcopy(self.fixture.plan)
        plan['modules']['FixtureA']['sha256'] = '1' * 64
        self.assertEqual(extension.select_reuse(modules, plan), set())

    def test_changed_child_preserves_only_unchanged_parent(self):
        modules = self.fixture.verify()['modules']
        plan = copy.deepcopy(self.fixture.plan)
        plan['modules']['FixtureB']['sha256'] = '1' * 64
        self.assertEqual(extension.select_reuse(modules, plan), {'FixtureA'})

    def test_changed_import_graph_refuses_old_dependent(self):
        modules = self.fixture.verify()['modules']
        plan = copy.deepcopy(self.fixture.plan)
        plan['modules']['FixtureB']['imports'] = []
        plan['targets'] = ['FixtureA', 'FixtureB']
        self.assertEqual(extension.select_reuse(modules, plan), {'FixtureA'})

    def test_copy_is_exclusive_and_hash_checked(self):
        source = self.fixture.origin / 'FixtureA.vo'
        target = self.fixture.base / 'copy.vo'
        extension.copy_checked(source, target, sha(source))
        self.assertEqual(target.read_bytes(), source.read_bytes())
        with self.assertRaises(FileExistsError): extension.copy_checked(source, target, sha(source))
        with self.assertRaises(RuntimeError): extension.copy_checked(source, self.fixture.base / 'bad.vo', '0' * 64)

    def test_metadata_snapshots_preserve_original_bytes(self):
        checked = self.fixture.verify()
        build = self.fixture.base / 'snapshots'
        snapshots = extension.snapshot_origin(checked, build)
        self.assertEqual(set(snapshots), set(checked['metadata']))
        for path, row in snapshots.items():
            self.assertEqual(Path(path).read_bytes(), Path(row['snapshot']).read_bytes())

    def run_mocked_extension(self, mutate_kernel=False):
        fixture = self.fixture
        newroot = fixture.base / 'new-sources'
        newroot.mkdir()
        plan = copy.deepcopy(fixture.plan)
        # Keep A reusable, alter B, add C that depends on B. The new pin map
        # explicitly describes the changed B; no old provenance is edited.
        for name, imports in [('FixtureB', ['FixtureA']), ('FixtureC', ['FixtureB'])]:
            source = newroot / (name + '.v')
            source.write_text('(* synthetic changed/new source: ' + name + ' *)\n')
            plan['modules'][name] = {'path': str(source), 'sha256': sha(source), 'imports': imports}
        plan['order'] = ['FixtureA', 'FixtureB', 'FixtureC']
        plan['targets'] = ['FixtureC']
        planpath, pinpath, build = fixture.base / 'new-plan.json', fixture.base / 'new-pins.json', fixture.base / 'new-build'
        put(planpath, plan)
        put(pinpath, {n: row['sha256'] for n, row in plan['modules'].items()})
        calls = []
        def fake_run(command, cwd, evidence, inputs, outputs, *limits):
            calls.append(command)
            if Path(command[0]).name == 'coqdep':
                if '-sort' in command:
                    log = ' '.join(n + '.v' for n in plan['order']) + '\n'
                else:
                    log = ''.join(n + '.vo: ' + n + '.v ' + ' '.join(d + '.vo' for d in plan['modules'][n]['imports']) + '\n' for n in plan['order'])
            elif Path(command[0]).name == 'coqc':
                log = ''
                for p in outputs: p.write_text('SYNTHETIC NEW OBJECT; NOT A PROOF: ' + p.name)
            else:
                self.assertEqual(Path(command[0]).name, 'coqchk')
                log = GOOD_SUMMARY
                if mutate_kernel:
                    (build / 'FixtureA.vo').chmod(0o644)
                    (build / 'FixtureA.vo').write_text('changed during simulated kernel')
            attempt, _ = fixture.receipt(command, cwd, inputs, outputs, log)
            return attempt, extension.read(attempt / 'receipt.json')
        argv = ['rocq_extend.py', '--origin-kernel-result', str(fixture.resultpath),
                '--origin-kernel-result-sha256', fixture.resultsha, '--plan', str(planpath),
                '--origin-identity-sha256', fixture.identitysha,
                '--source-pins', str(pinpath), '--prefix', str(fixture.prefix), '--build', str(build),
                '--source-root', str(fixture.base)]
        with patch.object(sys, 'argv', argv), patch.object(extension.linux_job, 'run', side_effect=fake_run), patch.dict(os.environ, {'PATH': os.environ.get('PATH', '')}, clear=True), redirect_stdout(io.StringIO()):
            if mutate_kernel:
                with self.assertRaises(RuntimeError): extension.main()
            else:
                extension.main()
        return build, calls

    def test_mocked_full_extension_reuses_only_exact_ancestry_and_rechecks_whole_target(self):
        build, calls = self.run_mocked_extension()
        result = extension.read(build / 'extension-result.json')
        self.assertEqual(result['status'], 'extension_recursive_kernel_check_passed')
        self.assertEqual((result['compiled_modules'], result['reused_modules']), (2, 1))
        self.assertEqual(result['origin_identity_sha256'], self.fixture.identitysha)
        self.assertEqual([c[-1] for c in calls if Path(c[0]).name == 'coqc'], ['FixtureB.v', 'FixtureC.v'])
        self.assertEqual(calls[-1][-1], 'ConLeche.FixtureC')
        self.assertEqual(extension.read(build / 'copies/FixtureA.json')['kind'], 'verified_origin_byte_copy_not_compilation')
        self.assertFalse(result['proof_acceptance'])
        self.assertFalse(result['full_port_complete'])

    def test_mutation_during_mocked_kernel_never_gets_success_result(self):
        build, _ = self.run_mocked_extension(mutate_kernel=True)
        self.assertEqual(extension.read(build / 'extension-result.json')['status'], 'not_passed')

if __name__ == '__main__':
    unittest.main(verbosity=2)
