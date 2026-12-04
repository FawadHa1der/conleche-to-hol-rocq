#!/usr/bin/env python3
"""Regression for the actual writer's embedded inventory, using fake bytes only.

The fixture mirrors the preserved archive's member layout. Every modified tar
is rehashed into a new synthetic manifest/spec, so rejection tests the semantic
member contract rather than a stale outer digest. No proof tools are invoked.
"""
import sys
sys.dont_write_bytecode = True
import copy
import io
from pathlib import Path
import tarfile
import tempfile
import unittest

import rocq_failed_main_prefix_common_v2 as old
import rocq_failed_main_prefix_common_v3 as common
from failed_main_prefix_test_support_v3 import FailedMainFixture, fake_only, readonly, sha

SIDECAR = 'preservation/inventory-before.json'


class InventorySidecarTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix='fake-failed-main-sidecar-v3-')
        self.addCleanup(self.tmp.cleanup)
        self.guard = fake_only()
        self.guard.__enter__()
        self.addCleanup(self.guard.__exit__, None, None, None)
        self.fixture = FailedMainFixture(Path(self.tmp.name))

    def verify(self):
        with readonly():
            return common.verify_failed_origin(self.fixture.spec)

    def rewrite(self, change):
        f = self.fixture
        new = f.archive_root / 'changed.tar.gz'
        with tarfile.open(f.archive_path, 'r:gz') as source, \
                tarfile.open(new, 'w:gz', format=tarfile.PAX_FORMAT, dereference=False) as target:
            for member in source:
                payload = source.extractfile(member).read() if member.isfile() else None
                rows = change(copy.deepcopy(member), payload) if member.name == SIDECAR else [(member, payload)]
                for changed, data in rows:
                    target.addfile(changed, io.BytesIO(data) if data is not None else None)
        f.archive_path = new
        manifest = common.ext.read(f.archive_manifest)
        manifest['archive'].update(path=str(new), sha256=sha(new), bytes=new.stat().st_size)
        f.put(f.archive_manifest, manifest)
        f.spec = f.make_spec()

    def refuse(self, change, reason):
        self.rewrite(change)
        with self.assertRaisesRegex(RuntimeError, reason):
            self.verify()

    def test_actual_writer_layout_is_accepted_and_old_validator_reproduces_failure(self):
        f = self.fixture
        with tarfile.open(f.archive_path, 'r:gz') as stream:
            self.assertEqual([m.name for m in stream], sorted(f.inventory['entries']) + [SIDECAR])
        with readonly(), self.assertRaisesRegex(RuntimeError, 'unlisted archive member: preservation/inventory-before.json'):
            old.verify_failed_origin(f.spec)
        info, audit = self.verify()
        self.assertEqual(info['subset_plan']['order'], ['FixtureA', 'FixtureB'])
        self.assertIn(str(f.inventory_before), audit.metadata)
        self.assertEqual(info['modules']['FixtureA']['kind'], 'reused_partial_certificate')
        self.assertEqual(info['modules']['FixtureB']['kind'], 'compiled')

    def test_missing_sidecar_is_rejected(self):
        self.refuse(lambda m, b: [], 'complete archive member/provenance set differs')

    def test_duplicate_sidecar_is_rejected(self):
        self.refuse(lambda m, b: [(m, b), (copy.deepcopy(m), b)], 'duplicate or unsafe archive member')

    def test_extra_preservation_sidecar_is_rejected(self):
        def change(m, b):
            extra = copy.deepcopy(m); extra.name = 'preservation/inventory-after.json'
            return [(m, b), (extra, b)]
        self.refuse(change, 'unlisted archive member')

    def test_wrong_sidecar_name_is_rejected(self):
        def change(m, b):
            m.name = 'preservation/other.json'; return [(m, b)]
        self.refuse(change, 'unlisted archive member')

    def test_trailing_slash_sidecar_alias_is_rejected(self):
        def change(m, b):
            m.name += '/'; return [(m, b)]
        self.refuse(change, 'inventory sidecar archive type/size/metadata differs')

    def test_dotdot_sidecar_alias_is_rejected(self):
        def change(m, b):
            m.name = 'preservation/../preservation/inventory-before.json'; return [(m, b)]
        self.refuse(change, 'duplicate or unsafe archive member')

    def test_absolute_sidecar_alias_is_rejected(self):
        def change(m, b):
            m.name = '/' + m.name; return [(m, b)]
        self.refuse(change, 'duplicate or unsafe archive member')

    def test_symlink_sidecar_is_rejected(self):
        def change(m, b):
            m.type = tarfile.SYMTYPE; m.linkname = str(self.fixture.inventory_before); m.size = 0
            return [(m, None)]
        self.refuse(change, 'inventory sidecar archive type/size/metadata differs')

    def test_hardlink_sidecar_is_rejected(self):
        def change(m, b):
            m.type = tarfile.LNKTYPE; m.linkname = 'generation/request.json'; m.size = 0
            return [(m, None)]
        self.refuse(change, 'inventory sidecar archive type/size/metadata differs')

    def test_directory_sidecar_is_rejected(self):
        def change(m, b):
            m.type = tarfile.DIRTYPE; m.size = 0; return [(m, None)]
        self.refuse(change, 'inventory sidecar archive type/size/metadata differs')

    def test_wrong_sidecar_bytes_same_size_are_rejected(self):
        self.refuse(lambda m, b: [(m, b'!' + b[1:])], 'inventory sidecar bytes differ')

    def test_wrong_sidecar_size_is_rejected(self):
        def change(m, b):
            m.size += 1; return [(m, b + b' ')]
        self.refuse(change, 'inventory sidecar archive type/size/metadata differs')

    def test_wrong_sidecar_mode_is_rejected(self):
        def change(m, b):
            m.mode ^= 0o100; return [(m, b)]
        self.refuse(change, 'inventory sidecar archive type/size/metadata differs')

    def test_wrong_sidecar_uid_is_rejected(self):
        def change(m, b):
            m.uid += 1; return [(m, b)]
        self.refuse(change, 'inventory sidecar archive type/size/metadata differs')

    def test_wrong_sidecar_gid_is_rejected(self):
        def change(m, b):
            m.gid += 1; return [(m, b)]
        self.refuse(change, 'inventory sidecar archive type/size/metadata differs')

    def test_wrong_sidecar_mtime_is_rejected(self):
        def change(m, b):
            m.mtime += 1; m.pax_headers['mtime'] = str(m.mtime); return [(m, b)]
        self.refuse(change, 'inventory sidecar archive type/size/metadata differs')

    def test_extra_sidecar_pax_metadata_is_rejected(self):
        def change(m, b):
            m.pax_headers['comment'] = 'not emitted by the historical writer'; return [(m, b)]
        self.refuse(change, 'inventory sidecar archive type/size/metadata differs')


if __name__ == '__main__':
    unittest.main()
