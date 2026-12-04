"""Independent pure source/fixture review; no actual generation or proof tools."""
import sys
sys.dont_write_bytecode = True
from pathlib import Path
import ast
import copy
import datetime
import hashlib
import io
import json
import os
import stat
import tarfile
import tempfile
import unittest

BASE = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
OUT = BASE / 'evidence/failed-main-prefix-independent-source-v3'
sys.path.insert(0, str(BASE))
import rocq_failed_main_prefix_common_v3 as common
from failed_main_prefix_test_support_v3 import FailedMainFixture, fake_only, readonly

SHA = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
SIDECAR = 'preservation/inventory-before.json'
checked = {}


def bind(path, expected=None):
    path = Path(path)
    got = SHA(path)
    if expected is not None and got != expected:
        raise RuntimeError('independent source anchor differs: ' + str(path))
    if str(path) in checked and checked[str(path)] != got:
        raise RuntimeError('independent input changed: ' + str(path))
    checked[str(path)] = got
    return got


freeze = BASE / 'evidence/failed-main-prefix-candidate-v3/source-code-freeze.json'
bind(freeze, 'cbf194b61d1a9274c2a47a598750639d611f859da65f0cbbc9ef22bc9143f0e9')
frozen = json.loads(freeze.read_text())
for field in ('sources', 'preserved_v2_sources', 'controls'):
    for name, digest in frozen[field].items():
        bind(BASE / name, digest)
bind(BASE / 'ROCQ_FAILED_MAIN_PREFIX_IMPLEMENTATION_V3.md')
bind(Path(__file__).resolve())
for name, digest in common.PINNED.items():
    bind(BASE / name, digest)


def normalized(text):
    text = text.replace('_v3', '_v2')
    for name in ('COMMON_SHA', 'PRODUCER_SHA'):
        rows = text.splitlines()
        text = '\n'.join(name + " = 'VERSIONED_SOURCE_PIN'" if row.startswith(name + ' = ') else row for row in rows)
    return ast.parse(text)


for stem in ('rocq_failed_main_prefix', 'review_rocq_failed_main_prefix'):
    left = ast.dump(normalized((BASE / (stem + '_v2.py')).read_text()), include_attributes=False)
    right = ast.dump(normalized((BASE / (stem + '_v3.py')).read_text()), include_attributes=False)
    if left != right:
        raise RuntimeError('unreviewed producer/auditor logic difference: ' + stem)
old_tree = normalized((BASE / 'rocq_failed_main_prefix_common_v2.py').read_text())
new_tree = normalized((BASE / 'rocq_failed_main_prefix_common_v3.py').read_text())
old_nodes = {getattr(node, 'name', 'top_' + str(i)): ast.dump(node, include_attributes=False)
             for i, node in enumerate(old_tree.body)}
new_nodes = {getattr(node, 'name', 'top_' + str(i)): ast.dump(node, include_attributes=False)
             for i, node in enumerate(new_tree.body)}
changed_nodes = sorted(k for k in set(old_nodes) | set(new_nodes) if old_nodes.get(k) != new_nodes.get(k))
if changed_nodes != ['verify_archive']:
    raise RuntimeError('unreviewed common logic changes: ' + repr(changed_nodes))


class ExtraArchiveCases(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix='independent-prefix-v3-')
        self.addCleanup(self.temp.cleanup)
        self.guard = fake_only()
        self.guard.__enter__()
        self.addCleanup(self.guard.__exit__, None, None, None)
        self.f = FailedMainFixture(Path(self.temp.name))

    def verify(self):
        with readonly():
            return common.verify_failed_origin(self.f.spec)

    def changed_archive(self, alter):
        f = self.f
        target_path = f.archive_root / 'independent-modified.tar.gz'
        with tarfile.open(f.archive_path, 'r:gz') as source, \
                tarfile.open(target_path, 'w:gz', format=tarfile.PAX_FORMAT, dereference=False) as target:
            for member in source:
                data = source.extractfile(member).read() if member.isfile() else None
                if member.name == SIDECAR:
                    member, data = alter(copy.deepcopy(member), data)
                target.addfile(member, io.BytesIO(data) if data is not None else None)
        f.archive_path = target_path
        manifest = common.ext.read(f.archive_manifest)
        manifest['archive'].update(path=str(target_path), sha256=SHA(target_path), bytes=target_path.stat().st_size)
        manifest['inventory_before'] = f.binding(f.inventory_before)
        manifest['inventory_after'] = f.binding(f.inventory_after)
        f.put(f.archive_manifest, manifest)
        f.spec = f.make_spec()

    def test_complete_new_writer_layout_readonly_and_sidecar_retained(self):
        info, audit = self.verify()
        self.assertEqual(info['subset_plan']['order'], ['FixtureA', 'FixtureB'])
        self.assertEqual(audit.metadata[str(self.f.inventory_before)], SHA(self.f.inventory_before))
        with readonly():
            audit.recheck()

    def test_current_inventory_source_external_hardlink_rejected(self):
        os.link(self.f.inventory_before, self.f.archive_root / 'inventory-hardlink.json')
        with self.assertRaisesRegex(RuntimeError, 'inventory sidecar source must be a singly linked regular file'):
            self.verify()

    def test_sidecar_collision_inside_inventory_entries_rejected(self):
        f = self.f
        f.inventory['entries'][SIDECAR] = f._entry(f.inventory_before)
        f.put(f.inventory_before, f.inventory)
        f.put(f.inventory_after, f.inventory)
        def alter(member, data):
            data = f.inventory_before.read_bytes()
            member.size = len(data)
            s = f.inventory_before.stat()
            member.mode = stat.S_IMODE(s.st_mode); member.uid = s.st_uid; member.gid = s.st_gid
            member.mtime = s.st_mtime; member.pax_headers = {'mtime': str(s.st_mtime)}
            return member, data
        self.changed_archive(alter)
        with self.assertRaisesRegex(RuntimeError, 'inventory sidecar must not be an ordinary inventory entry'):
            self.verify()

    def test_dot_prefix_alias_rejected(self):
        def alter(member, data):
            member.name = './' + member.name
            return member, data
        self.changed_archive(alter)
        with self.assertRaisesRegex(RuntimeError, 'unlisted archive member'):
            self.verify()

    def test_double_separator_alias_rejected(self):
        def alter(member, data):
            member.name = 'preservation//inventory-before.json'
            return member, data
        self.changed_archive(alter)
        with self.assertRaisesRegex(RuntimeError, 'unlisted archive member'):
            self.verify()

    def test_equal_numeric_noncanonical_pax_timestamp_rejected(self):
        def alter(member, data):
            member.pax_headers['mtime'] += '0'
            self.assertEqual(float(member.pax_headers['mtime']), member.mtime)
            return member, data
        self.changed_archive(alter)
        with self.assertRaisesRegex(RuntimeError, 'inventory sidecar archive type/size/metadata differs'):
            self.verify()

    def test_current_inventory_mode_change_against_archive_rejected(self):
        self.f.inventory_before.chmod(stat.S_IMODE(self.f.inventory_before.stat().st_mode) ^ 0o100)
        with self.assertRaisesRegex(RuntimeError, 'inventory sidecar archive type/size/metadata differs'):
            self.verify()

    def test_late_inventory_byte_mutation_detected_by_returned_audit(self):
        info, audit = self.verify()
        self.f.inventory_before.chmod(0o600)
        self.f.inventory_before.write_bytes(b'late synthetic corruption')
        with readonly(), self.assertRaisesRegex(RuntimeError, 'evidence changed'):
            audit.recheck()


if OUT.exists():
    raise RuntimeError('independent evidence directory already exists')
OUT.mkdir()
with (OUT / 'independent-fixtures.log').open('x') as log:
    result = unittest.TextTestRunner(stream=log, verbosity=2).run(unittest.defaultTestLoader.loadTestsFromTestCase(ExtraArchiveCases))
for path, digest in checked.items():
    if SHA(path) != digest:
        raise RuntimeError('independent input changed after fixtures: ' + path)
record = {'schema': 'failed_main_prefix_v3_independent_fixture_results',
          'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
          'tests_run': result.testsRun, 'failures': len(result.failures), 'errors': len(result.errors),
          'passed': result.wasSuccessful(), 'changed_common_functions_after_version_normalization': changed_nodes,
          'producer_and_auditor_ast_identical_after_version_pin_normalization': True,
          'checked_files': checked, 'source_control_bytes_unchanged': True,
          'actual_proof_tools_executed': False, 'actual_generation_or_prefix_read': False,
          'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False}
with (OUT / 'independent-fixtures.json').open('x') as stream:
    json.dump(record, stream, indent=2, sort_keys=True); stream.write('\n')
print(json.dumps({k: v for k, v in record.items() if k != 'checked_files'}, sort_keys=True))
sys.exit(0 if result.wasSuccessful() else 1)
