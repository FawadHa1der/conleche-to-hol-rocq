#!/usr/bin/env python3
"""Fake Main completed-result audits; no real proof tools/processes/locks."""
import sys
sys.dont_write_bytecode = True
import copy
from contextlib import redirect_stdout
import io
import json
import os
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

import review_rocq_main_extension as review
from test_rocq_extend import GOOD_SUMMARY, put, sha
from test_review_rocq_extension_v3 import SyntheticFixture, readonly

class Case:
    def __init__(self, base, partial=True, all_reused=False):
        self.base, self.is_partial = base, partial
        self.fixture = SyntheticFixture(base)
        self.prefix = self.fixture.prefix
        self.build = base / 'extension'
        self.plan = copy.deepcopy(self.fixture.plan)
        self.plan.update(proof_acceptance=False, full_port_complete=False)
        if partial:
            (self.fixture.origin / 'compiled/FixtureB.json').unlink()
            self.fixture.resultpath.unlink()
            self.parent = base / 'partial'
            review.partial.partial.prepare(self.fixture.origin, self.fixture.identitysha, self.prefix, self.parent, 1)
            def fake_kernel(command, cwd, evidence, inputs, outputs, *limits):
                attempt, _ = self.fixture.receipt(command, cwd, inputs, outputs, GOOD_SUMMARY)
                self.fixture.set_policy(attempt, review.policy(*limits))
                return attempt, review.full.read(attempt / 'receipt.json')
            with patch('linux_job.run', side_effect=fake_kernel), patch.dict(os.environ, {'PATH': os.environ.get('PATH', '')}, clear=True):
                review.partial.partial.execute(self.parent, sha(self.parent / 'preflight.json'), self.prefix)
            self.parent_result = self.parent / 'partial-result.json'
        if all_reused:
            self.plan['order'], self.plan['targets'] = ['FixtureA'], ['FixtureA']
            self.plan['modules'] = {'FixtureA': self.plan['modules']['FixtureA']}
        else:
            source = base / 'FixtureC.v'
            source.write_text('(* synthetic new module; never compiled *)\n')
            self.plan['order'].append('FixtureC')
            self.plan['targets'] = ['FixtureC']
            self.plan['modules']['FixtureC'] = {'path': str(source), 'sha256': sha(source), 'imports': ['FixtureB']}
        self.plan_path, self.pins_path = base / 'plan.json', base / 'pins.json'
        put(self.plan_path, self.plan)
        put(self.pins_path, {n: row['sha256'] for n, row in self.plan['modules'].items()})
        driver_path = review.CLOUD / ('rocq_extend_main_partial.py' if partial else 'rocq_extend.py')
        argv = ['python3', str(driver_path), '--plan', str(self.plan_path), '--source-pins', str(self.pins_path),
                '--prefix', str(self.prefix), '--build', str(self.build), '--source-root', str(base)]
        if partial:
            argv += ['--partial-result', str(self.parent_result), '--partial-result-sha256', sha(self.parent_result)]
        else:
            argv += ['--origin-kernel-result', str(self.fixture.resultpath), '--origin-kernel-result-sha256', self.fixture.resultsha,
                     '--origin-identity-sha256', self.fixture.identitysha,
                     '--compile-rss-gib', '2', '--audit-rss-gib', '2', '--audit-seconds', '1800']
        def fake_run(command, cwd, evidence, inputs, outputs, *limits):
            tool = Path(command[0]).name
            if tool == 'coqdep':
                log = ' '.join(n + '.v' for n in self.plan['order']) + '\n' if '-sort' in command else \
                    ''.join(n + '.vo: ' + n + '.v ' + ' '.join(d + '.vo' for d in self.plan['modules'][n]['imports']) + '\n' for n in self.plan['order'])
            elif tool == 'coqc':
                log = ''
                for path in outputs:
                    path.write_text('SYNTHETIC OBJECT; NOT A PROOF: ' + path.name)
            else:
                assert tool == 'coqchk'
                log = GOOD_SUMMARY
            attempt, _ = self.fixture.receipt(command, cwd, inputs, outputs, log)
            self.fixture.set_policy(attempt, review.policy(*limits))
            return attempt, review.full.read(attempt / 'receipt.json')
        with patch('linux_job.run', side_effect=fake_run), patch.object(sys, 'argv', argv[1:]), \
                patch.dict(os.environ, {'PATH': os.environ.get('PATH', '')}, clear=True), redirect_stdout(io.StringIO()):
            (review.partial if partial else review.full).main()
        self.result_path = self.build / ('main-partial-extension-result.json' if partial else 'extension-result.json')
        self.identity_path, self.request_path = self.build / 'identity.json', self.build / 'request.json'
        identity = review.full.read(self.identity_path)
        self.launch_path = base / 'reviewed-launch.json'
        launch = {'command_argv': argv, 'driver_sha256': identity['driver_sha256'], 'plan_sha256': identity['plan_sha256'],
                  'source_pins_sha256': identity['source_pins_sha256'], 'proof_acceptance': False, 'full_port_complete': False}
        if partial:
            launch['partial_certificate_sha256'] = identity['partial_certificate_sha256']
        else:
            launch.update(origin_result_sha256=identity['origin_kernel_result_sha256'], origin_identity_sha256=identity['origin_identity_sha256'])
        put(self.launch_path, launch)
        self.anchors = [sha(self.result_path), sha(self.identity_path), sha(self.request_path)]
        self.launch_sha = sha(self.launch_path)

    def audit(self):
        with readonly(), patch('rocq_extend_main_partial.main', side_effect=AssertionError('producer execution forbidden during audit')):
            return review.verify_completed_main_extension(self.result_path, *self.anchors, self.prefix)

    def put(self, path, row):
        path.chmod(0o644)
        put(path, row)

    def mutate_json(self, path, change):
        row = review.full.read(path)
        change(row)
        self.put(path, row)

    def reanchor_result(self):
        self.anchors[0] = sha(self.result_path)

    def rewrite_command_receipt(self, label, change):
        result = review.full.read(self.result_path)
        ref = next(r for r in result['commands'] if r['label'] == label)
        path = Path(ref['receipt'])
        row = review.full.read(path)
        change(row)
        request = review.full.read(path.with_name('request.json'))
        for key in ('command', 'cwd', 'executable', 'inputs', 'expected_outputs', 'runner_sha256', 'policy'):
            request[key] = row[key]
        self.put(path.with_name('request.json'), request)
        row['evidence_files'] = {name: sha(path.with_name(name)) for name in row['evidence_files']}
        self.put(path, row)
        digest = sha(path)
        ref['receipt_sha256'] = digest
        if label.startswith('compile_'):
            self.mutate_json(self.build / 'compiled' / (label[8:] + '.json'), lambda m: m.update(receipt_sha256=digest))
        elif label == 'recursive_kernel':
            result['kernel_receipt']['receipt_sha256'] = digest
        else:
            self.mutate_json(self.build / ('coqdep.json' if label == 'coqdep_sort' else 'dependency-adjacency.json'),
                             lambda m: m.update(receipt_sha256=digest))
        self.put(self.result_path, result)
        self.reanchor_result()

class MainAuditTests(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory(prefix='synthetic-main-readonly-')
        self.addCleanup(self.tmp.cleanup);self.base=Path(self.tmp.name)
        for target in ('linux_job.run','subprocess.Popen','fcntl.flock'):
            blocker=patch(target,side_effect=AssertionError('real process/proof/lock forbidden'))
            blocker.start();self.addCleanup(blocker.stop)
    def case(self, all_reused=False):return Case(self.base,all_reused=all_reused)

    def test_complete_main_chain_no_writes_or_acceptance(self):
        c=self.case();before={str(p):sha(p) for p in self.base.rglob('*') if p.is_file()}
        r=c.audit()
        self.assertEqual((r['reused_modules'],r['compiled_modules']),(1,2))
        self.assertEqual(r['driver_sha256'],review.PRODUCER_SHA)
        self.assertEqual(r['schema'],'rocq_main_completed_extension_readonly_review_v1')
        self.assertEqual(r['resource_policies']['compile_FixtureB']['rss_cap_bytes'],12*review.GIB)
        self.assertEqual(r['resource_policies']['recursive_kernel']['rss_cap_bytes'],16*review.GIB)
        self.assertFalse(r['proof_acceptance']);self.assertFalse(r['full_port_complete']);self.assertFalse(r['usable_as_origin'])
        self.assertEqual(before,{str(p):sha(p) for p in self.base.rglob('*') if p.is_file()})

    def test_all_reused_still_requires_whole_kernel(self):
        c=self.case(all_reused=True);r=c.audit()
        self.assertEqual(r['compiled_modules'],0)
        self.assertEqual([v['label'] for v in r['commands']],['coqdep_sort','coqdep_adjacency','recursive_kernel'])
        c.mutate_json(c.result_path,lambda row:row.pop('kernel_receipt'));c.reanchor_result()
        with self.assertRaises((RuntimeError,KeyError)):c.audit()

    def test_explicit_three_anchors_required(self):
        c=self.case()
        for i in range(3):
            for invalid in (None,'','0'*63,'A'*64,'0'*64):
                old=c.anchors[i];c.anchors[i]=invalid
                with self.subTest(index=i,value=invalid),self.assertRaises(RuntimeError):c.audit()
                c.anchors[i]=old

    def test_old_producer_and_main_schema_forgery_refused(self):
        c=self.case();original=review.full.read(c.result_path)
        for key,value in [('driver_sha256',review.reviewed.PINNED['rocq_extend_partial_v3.py']),('schema','rocq_partial_extension_result_v3'),('status','not_passed'),('proof_acceptance',0),('full_port_complete',True)]:
            c.put(c.result_path,{**original,key:value});c.reanchor_result()
            with self.subTest(key=key),self.assertRaises(RuntimeError):c.audit()

    def test_duplicate_result_keys_and_nonfinite_json_refused(self):
        c=self.case();text=c.result_path.read_text().rstrip()
        c.result_path.chmod(0o644);c.result_path.write_text(text[:-1]+',"proof_acceptance":false}\n');c.reanchor_result()
        with self.assertRaisesRegex(RuntimeError,'duplicate JSON key'):c.audit()
        for value in ('{"n":NaN}','{"n":1e309}'):
            with self.assertRaises(RuntimeError):review.strict_json(value)

    def test_current_request_reanchor_cannot_change_fixed_main_profile(self):
        c=self.case();c.mutate_json(c.request_path,lambda row:row.update(compile_rss_gib=4));c.anchors[2]=sha(c.request_path)
        with self.assertRaisesRegex(RuntimeError,'fixed profile'):c.audit()

    def test_self_consistent_compile_receipt_and_marker_policy_forgery(self):
        c=self.case();c.rewrite_command_receipt('compile_FixtureC',lambda row:row['policy'].update(rss_cap_bytes=4*review.GIB))
        c.mutate_json(c.build/'compiled/FixtureC.json',lambda row:row['resource_policy'].update(rss_cap_bytes=4*review.GIB))
        with self.assertRaisesRegex(RuntimeError,'expected resource policy'):c.audit()

    def test_self_consistent_kernel_policy_forgery(self):
        c=self.case();c.rewrite_command_receipt('recursive_kernel',lambda row:row['policy'].update(rss_cap_bytes=4*review.GIB))
        with self.assertRaisesRegex(RuntimeError,'expected resource policy'):c.audit()

    def test_source_or_prerequisite_control_omission_refused(self):
        c=self.case();c.rewrite_command_receipt('compile_FixtureC',lambda row:row['inputs'].pop(str(c.build/'FixtureB.vo')))
        with self.assertRaisesRegex(RuntimeError,'linkage mismatch'):c.audit()

    def test_missing_frozen_baseline_input_refused(self):
        c=self.case();c.rewrite_command_receipt('recursive_kernel',lambda row:row['inputs'].pop(str(review.CLOUD/'rocq_extend_partial_v3.py')))
        with self.assertRaisesRegex(RuntimeError,'linkage mismatch'):c.audit()

    def test_changed_current_source_refused(self):
        c=self.case();(self.base/'FixtureC.v').write_text('changed')
        with self.assertRaisesRegex(RuntimeError,'anchored evidence'):c.audit()

    def test_changed_staged_source_refused(self):
        c=self.case();p=c.build/'FixtureC.v';p.chmod(0o644);p.write_text('changed')
        with self.assertRaisesRegex(RuntimeError,'anchored evidence'):c.audit()

    def test_changed_copy_lineage_refused(self):
        c=self.case();c.mutate_json(c.build/'copies/FixtureA.json',lambda row:row['original_compile_receipt'].update(receipt_sha256='0'*64))
        with self.assertRaises(RuntimeError):c.audit()

    def test_changed_origin_identity_and_certificate_refused(self):
        c=self.case();c.mutate_json(c.fixture.origin/'identity.json',lambda row:row.update(driver_sha256='0'*64))
        with self.assertRaises(RuntimeError):c.audit()

    def test_extra_objects_markers_and_hidden_attempts_refused(self):
        c=self.case();extra=c.build/'Unexpected.vo';extra.write_text('fake')
        with self.assertRaisesRegex(RuntimeError,'file set differs'):c.audit()
        extra.unlink();put(c.build/'evidence/unfinished/request.json',{})
        with self.assertRaisesRegex(RuntimeError,'file set differs'):c.audit()

    def test_kernel_target_subset_refused(self):
        c=self.case();c.rewrite_command_receipt('recursive_kernel',lambda row:row['command'].__setitem__(-1,'ConLeche.FixtureA'))
        with self.assertRaisesRegex(RuntimeError,'linkage mismatch'):c.audit()

    def test_unsafe_kernel_log_even_when_rehashed_refused(self):
        c=self.case();r=review.full.read(c.result_path);p=Path(r['kernel_receipt']['receipt']).with_name('command.log')
        p.write_text(GOOD_SUMMARY.replace('Axioms: <none>','Axioms: Unsafe'));c.rewrite_command_receipt('recursive_kernel',lambda row:None)
        with self.assertRaisesRegex(RuntimeError,'assumption category'):c.audit()
        for category in review.full.fresh.CATEGORIES:
            with self.assertRaises(RuntimeError):review.full.fresh.kernel_summary(GOOD_SUMMARY.replace(category+' <none>',category+' Unsafe'))

    def mutate_after_second_origin(self,action):
        original=review.partial.verify_origin;count=0
        def changing(*args):
            nonlocal count
            count+=1;result=original(*args)
            if count==2:action()
            return result
        return patch.object(review.partial,'verify_origin',side_effect=changing)

    def test_current_source_alias_retarget_after_origin_refused(self):
        c=self.case();source=self.base/'FixtureC.v';old=self.base/'retained.v';new=self.base/'changed.v'
        source.rename(old);new.write_text('changed');source.symlink_to(old);unlink,symlink=os.unlink,os.symlink
        def action():unlink(source);symlink(new,source)
        with self.mutate_after_second_origin(action),self.assertRaisesRegex(RuntimeError,'path binding changed'):c.audit()

    def test_compiled_directory_alias_retarget_after_origin_refused(self):
        c=self.case();directory=c.build/'compiled';old=self.base/'retained';new=self.base/'changed'
        directory.rename(old);shutil.copytree(old,new);c.mutate_json(new/'FixtureC.json',lambda row:row.update(source_sha256='0'*64))
        directory.symlink_to(old,target_is_directory=True);unlink,symlink=os.unlink,os.symlink
        def action():unlink(directory);symlink(new,directory,target_is_directory=True)
        with self.mutate_after_second_origin(action),self.assertRaisesRegex(RuntimeError,'path binding changed'):c.audit()

    def external_alias_case(self):
        base_fixture=SyntheticFixture
        class Aliased(base_fixture):
            def __init__(self,base):
                super().__init__(base);retained=base/'retained-pins.json';self.alternate=base/'changed-pins.json'
                self.pinpath.rename(retained);self.alternate.write_text('{}');self.pinpath.symlink_to(retained)
        with patch.object(sys.modules[__name__],'SyntheticFixture',Aliased):return self.case()

    def test_inherited_external_provenance_alias_is_bound_and_rechecked(self):
        c=self.external_alias_case();r=c.audit();self.assertIn(str(c.fixture.pinpath),r['path_bindings'])
        unlink,symlink=os.unlink,os.symlink
        def action():unlink(c.fixture.pinpath);symlink(c.fixture.alternate,c.fixture.pinpath)
        with self.mutate_after_second_origin(action),self.assertRaisesRegex(RuntimeError,'path binding changed'):c.audit()

    def test_tool_inventory_growth_after_final_origin_refused(self):
        c=self.case();original_io=io.open
        def action():
            with original_io(c.prefix/'lib/added','w') as f:f.write('synthetic external mutation')
        with self.mutate_after_second_origin(action),self.assertRaisesRegex(RuntimeError,'toolchain inventory changed'):c.audit()

    def test_alias_retarget_after_last_inventory_refused(self):
        c=self.case();original=c.result_path;alias=self.base/'result-alias';changed=self.base/'different-result';changed.write_text('{}')
        alias.symlink_to(original);c.result_path=alias;unlink,symlink=os.unlink,os.symlink
        libraries=review.full.fresh.libraries;calls=0
        def after(*args):
            nonlocal calls
            calls+=1;result=libraries(*args)
            if calls==3:unlink(alias);symlink(changed,alias)
            return result
        with patch.object(review.full.fresh,'libraries',side_effect=after),self.assertRaisesRegex(RuntimeError,'path binding changed'):c.audit()

if __name__=='__main__':unittest.main(verbosity=2)
