#!/usr/bin/env python3
"""Adversarial tests of the separate failed-Main pure origin validator.

All inputs are fake temporary evidence. Process/lock/live-native access is
blocked, and validator calls additionally run under filesystem write blockers.
"""
import sys
sys.dont_write_bytecode = True

import copy
import io
import json
import os
from pathlib import Path
import shutil
import tarfile
import tempfile
import unittest
from unittest.mock import patch

import rocq_failed_main_prefix_common_v4 as common
from failed_main_prefix_test_support_v4 import FailedMainFixture, fake_only, readonly, sha


class FailedMainOriginTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix='synthetic-failed-main-common-')
        self.addCleanup(self.tmp.cleanup)
        self.base = Path(self.tmp.name)
        self.blockers = fake_only()
        self.blockers.__enter__()
        self.addCleanup(self.blockers.__exit__, None, None, None)

    def case(self):
        return FailedMainFixture(self.base)

    def audit(self, fixture, spec=None):
        with readonly():
            return common.verify_failed_origin(fixture.spec if spec is None else spec)

    def rewrite_command(self, fixture, label, change):
        """Rehash receipt/request/link/archive so semantic validation must reject."""
        result = common.ext.read(fixture.result_path)
        ref = next(row for row in result['commands'] if row['label'] == label)
        path = Path(ref['receipt'])
        row = common.ext.read(path)
        change(row)
        request = common.ext.read(path.with_name('request.json'))
        for key in ('command', 'cwd', 'executable', 'inputs', 'expected_outputs', 'runner_sha256', 'policy'):
            request[key] = copy.deepcopy(row[key])
        fixture.put(path.with_name('request.json'), request)
        row['evidence_files'] = {name: sha(path.with_name(name)) for name in row['evidence_files']}
        fixture.put(path, row)
        ref['receipt_sha256'] = sha(path)
        name = label.removeprefix('compile_')
        if name in fixture.completed and name not in fixture.reused:
            fixture.mutate_json(fixture.build / 'compiled' / (name + '.json'),
                                lambda marker: marker.update(receipt_sha256=ref['receipt_sha256']))
        fixture.put(fixture.result_path, result)
        fixture.rearchive()

    def test_complete_two_history_prefix_is_read_only(self):
        fixture = self.case()
        before = {str(path): sha(path) for path in self.base.rglob('*') if path.is_file()}
        info, audit = self.audit(fixture)
        self.assertEqual(info['boundary'], fixture.spec['boundary'])
        self.assertEqual(info['subset_plan']['targets'], ['FixtureB'])
        self.assertEqual(set(info['modules']), {'FixtureA', 'FixtureB'})
        self.assertEqual(info['modules']['FixtureA']['kind'], 'reused_partial_certificate')
        self.assertEqual(info['modules']['FixtureB']['kind'], 'compiled')
        self.assertIn('original_compile_receipt', info['modules']['FixtureA']['lineage'])
        self.assertIn(str(fixture.failed_receipt), audit.metadata)
        self.assertEqual(before, {str(path): sha(path) for path in self.base.rglob('*') if path.is_file()})

    def test_repaired_current_working_source_is_not_historical_receipt_input(self):
        fixture = self.case()
        repaired = fixture.repair_working_source()
        info, _ = self.audit(fixture)
        self.assertNotEqual(sha(repaired), info['plan']['modules']['FixtureC']['sha256'])
        self.assertEqual(sha(fixture.build / 'FixtureC.v'), info['plan']['modules']['FixtureC']['sha256'])

    def test_root_prefix_alias_remains_supported(self):
        fixture = self.case()
        alias = self.base / 'prefix-alias'
        alias.symlink_to(fixture.prefix, target_is_directory=True)
        fixture.spec['prefix'] = str(alias)
        _, audit = self.audit(fixture)
        self.assertIn(str(alias), audit.bindings)

    def test_explicit_anchor_and_primitive_false_fields_are_required(self):
        fixture = self.case()
        for name in common.REF_NAMES:
            for bad in (None, '', 'A' * 64, '0' * 63, '0' * 64):
                spec = copy.deepcopy(fixture.spec)
                spec['bindings'][name]['sha256'] = bad
                with self.subTest(anchor=name, value=bad), self.assertRaises(RuntimeError):
                    self.audit(fixture, spec)
        for name in ('proof_acceptance', 'full_port_complete', 'usable_as_origin'):
            spec = copy.deepcopy(fixture.spec)
            spec[name] = 0
            with self.subTest(flag=name), self.assertRaises(RuntimeError):
                self.audit(fixture, spec)

    def test_completed_order_failed_suffix_reuse_and_frontier_are_exact(self):
        fixture = self.case()
        changes = {'completed': ['FixtureB', 'FixtureA'], 'failed': 'FixtureD',
                   'suffix': ['FixtureC'], 'reused': [], 'frontier': ['FixtureA']}
        for key, value in changes.items():
            spec = copy.deepcopy(fixture.spec)
            spec['boundary'][key] = value
            with self.subTest(boundary=key), self.assertRaisesRegex(RuntimeError, 'completed boundary'):
                self.audit(fixture, spec)

    def test_success_claim_or_extra_kernel_cannot_turn_failure_into_origin(self):
        fixture = self.case()
        fixture.mutate_json(fixture.result_path, lambda row: row.update(
            status='partial_origin_extension_recursive_kernel_check_passed', kernel_receipt={}))
        fixture.spec['bindings']['result'] = fixture.binding(fixture.result_path)
        with self.assertRaises(RuntimeError):
            self.audit(fixture)

    def test_self_consistent_bool_exit_is_not_integer_one(self):
        fixture = self.case()
        self.rewrite_command(fixture, 'compile_FixtureC', lambda row: row.update(exit_code=True))
        with self.assertRaisesRegex(RuntimeError, 'compiler exit1'):
            self.audit(fixture)

    def test_self_consistent_failed_policy_expansion_is_rejected(self):
        fixture = self.case()
        self.rewrite_command(fixture, 'compile_FixtureC',
                             lambda row: row['policy'].update(rss_cap_bytes=16 * common.GIB))
        with self.assertRaisesRegex(RuntimeError, 'failed receipt policy'):
            self.audit(fixture)

    def test_self_consistent_compiled_prerequisite_omission_is_rejected(self):
        fixture = self.case()
        self.rewrite_command(fixture, 'compile_FixtureB',
                             lambda row: row['inputs'].pop(str(fixture.build / 'FixtureA.vo')))
        with self.assertRaisesRegex(RuntimeError, 'linkage mismatch'):
            self.audit(fixture)

    def test_self_consistent_failed_control_omission_is_rejected(self):
        fixture = self.case()
        self.rewrite_command(fixture, 'compile_FixtureC',
                             lambda row: row['inputs'].pop(str(fixture.build / 'request.json')))
        with self.assertRaisesRegex(RuntimeError, 'failed receipt inputs'):
            self.audit(fixture)

    def test_failed_outputs_claim_is_rejected_after_all_rehashes(self):
        fixture = self.case()
        self.rewrite_command(fixture, 'compile_FixtureC', lambda row: row.update(outputs={}))
        with self.assertRaisesRegex(RuntimeError, 'must not supply an object'):
            self.audit(fixture)

    def test_missing_failure_raw_member_is_rejected_after_all_rehashes(self):
        fixture = self.case()
        self.rewrite_command(fixture, 'compile_FixtureC', lambda row: row['evidence_files'].pop('samples.jsonl'))
        with self.assertRaisesRegex(RuntimeError, 'four raw failure files'):
            self.audit(fixture)

    def test_failed_object_or_extra_attempt_cannot_hide_in_preserved_archive(self):
        fixture = self.case()
        (fixture.build / 'FixtureC.vo').write_text('UNVERIFIED FAILED OBJECT')
        fixture.rearchive()
        with self.assertRaisesRegex(RuntimeError, 'file set differs'):
            self.audit(fixture)

    def test_wrong_first_failed_command_is_rejected(self):
        fixture = self.case()
        fixture.mutate_json(fixture.result_path,
                            lambda row: row['commands'][-1].update(label='compile_FixtureD'))
        fixture.rearchive()
        with self.assertRaisesRegex(RuntimeError, 'first uncompleted module'):
            self.audit(fixture)

    def test_rehashed_copy_lineage_does_not_replace_ultimate_compiler(self):
        fixture = self.case()
        path = fixture.build / 'copies/FixtureA.json'
        fixture.mutate_json(path, lambda row: row['original_compile_receipt'].update(receipt_sha256='0' * 64))
        fixture.mutate_json(fixture.build / 'compiled/FixtureA.json',
                            lambda marker: marker.update(copy_receipt_sha256=sha(path)))
        fixture.rearchive()
        with self.assertRaisesRegex(RuntimeError, 'copy lineage'):
            self.audit(fixture)

    def test_repaired_working_bytes_cannot_replace_historical_archive_snapshot(self):
        fixture = self.case()
        fixture.repair_working_source()
        fixture.rearchive()
        with self.assertRaisesRegex(RuntimeError, 'historical repository provenance differs'):
            self.audit(fixture)

    def test_even_failed_suffix_staged_source_is_pinned(self):
        fixture = self.case()
        path = fixture.build / 'FixtureD.v'
        path.chmod(0o644)
        path.write_text('CHANGED STAGED UNATTEMPTED SOURCE')
        fixture.rearchive()
        with self.assertRaisesRegex(RuntimeError, 'anchored evidence changed'):
            self.audit(fixture)

    def test_missing_historical_source_member_with_consistent_tar_inventory_is_rejected(self):
        fixture = self.case()
        missing = 'external' + fixture.plan['modules']['FixtureC']['path']
        new_archive = fixture.archive_root / 'pruned.tar.gz'
        fixture.inventory['entries'].pop(missing)
        fixture.put(fixture.inventory_before, fixture.inventory)
        fixture.put(fixture.inventory_after, fixture.inventory)
        # Bind the pruned inventory sidecar consistently, so the intended
        # missing historical-source provenance check is still exercised.
        with tarfile.open(fixture.archive_path, 'r:gz') as source, tarfile.open(new_archive, 'w:gz', format=tarfile.PAX_FORMAT) as target:
            for member in source:
                if member.name not in (missing, 'preservation/inventory-before.json'):
                    target.addfile(member, io.BytesIO(source.extractfile(member).read()) if member.isfile() else None)
            target.add(fixture.inventory_before, arcname='preservation/inventory-before.json', recursive=False)
        fixture.archive_path = new_archive
        manifest = common.ext.read(fixture.archive_manifest)
        manifest['archive'].update(path=str(new_archive), sha256=sha(new_archive), bytes=new_archive.stat().st_size)
        manifest['inventory_before'] = fixture.binding(fixture.inventory_before)
        manifest['inventory_after'] = fixture.binding(fixture.inventory_after)
        fixture.put(fixture.archive_manifest, manifest)
        fixture.spec = fixture.make_spec()
        with self.assertRaisesRegex(RuntimeError, 'member/provenance set differs'):
            self.audit(fixture)

    def test_ultimate_object_change_is_not_hidden_by_main_copy(self):
        fixture = self.case()
        (fixture.fixture.origin / 'FixtureA.vo').write_text('CHANGED ULTIMATE OBJECT')
        with self.assertRaises(RuntimeError):
            self.audit(fixture)

    def test_prefix_nested_directory_alias_is_rejected(self):
        fixture = self.case()
        extra = self.base / 'untracked-package'
        extra.mkdir()
        (extra / 'unlisted.cmi').write_text('UNTRACKED TOOLCHAIN INPUT')
        (fixture.prefix / 'lib/alias').symlink_to(extra, target_is_directory=True)
        with self.assertRaisesRegex(RuntimeError, 'directory alias'):
            self.audit(fixture)

    def after_second_origin(self, action):
        original = common.old.verify_origin
        count = 0
        def hooked(*args, **kwargs):
            nonlocal count
            result = original(*args, **kwargs)
            count += 1
            if count == 2:
                action()
            return result
        return patch.object(common.old, 'verify_origin', side_effect=hooked)

    def test_late_failure_raw_change_is_detected(self):
        fixture = self.case()
        original_open = io.open
        def mutate():
            with original_open(fixture.failed_receipt.with_name('command.log'), 'w') as stream:
                stream.write('LATE CHANGED FAILURE LOG')
        with self.after_second_origin(mutate), self.assertRaisesRegex(RuntimeError, 'evidence changed'):
            self.audit(fixture)

    def test_late_regular_prefix_file_addition_is_detected(self):
        fixture = self.case()
        original_open = io.open
        def mutate():
            with original_open(fixture.prefix / 'lib/unlisted.cmi', 'w') as stream:
                stream.write('LATE UNTRACKED FILE')
        with self.after_second_origin(mutate), self.assertRaisesRegex(RuntimeError, 'toolchain inventory changed'):
            self.audit(fixture)

    def test_late_supplied_prefix_alias_retarget_is_detected(self):
        fixture = self.case()
        alternate = self.base / 'alternate-prefix'
        shutil.copytree(fixture.prefix, alternate)
        alias = self.base / 'prefix-alias'
        alias.symlink_to(fixture.prefix, target_is_directory=True)
        fixture.spec['prefix'] = str(alias)
        unlink, symlink = os.unlink, os.symlink
        def mutate():
            unlink(alias)
            symlink(alternate, alias, target_is_directory=True)
        with self.after_second_origin(mutate), self.assertRaisesRegex(RuntimeError, 'path binding changed'):
            self.audit(fixture)


if __name__ == '__main__':
    unittest.main(verbosity=2)
