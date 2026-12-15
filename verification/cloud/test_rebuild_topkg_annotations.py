"""Test the Linux Topkg repair with a private switch and a dummy compiler."""
import contextlib
import fcntl
import hashlib
import io
import json
import os
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest.mock import patch

import rebuild_topkg_annotations as repair


class TopkgTest(unittest.TestCase):
    def setUp(self):
        self.scope = contextlib.ExitStack()
        self.addCleanup(self.scope.close)
        self.scope.enter_context(contextlib.redirect_stdout(io.StringIO()))
        base = Path(self.scope.enter_context(tempfile.TemporaryDirectory()))
        self.prefix = base / 'switch'
        self.stage = base / 'runs'
        self.lock = base / 'proof.lock'
        self.manifest = base / 'inventory.json'
        self.src = self.prefix / 'lib/topkg'
        self.src.mkdir(parents=True)
        (self.prefix / 'bin').mkdir()
        (self.prefix / 'bin/ocamlc.opt').write_bytes(b'dummy')
        (self.src / 'topkg.cmi').write_bytes(b'interface')
        modules = ['topkg'] + [f'topkg_{i}' for i in range(19)]
        files = {'pkg/pkg.ml': ''.join(f'#mod_use "{name}.ml"\n' for name in modules).encode()}
        for name in modules:
            for ext in ('.ml', '.mli'):
                files['src/' + name + ext] = b'source'
                (self.src / (name + ext)).write_bytes(b'source')
            for ext in ('.cmt', '.cmti'):
                (self.src / (name + ext)).write_bytes(b'pinned')
        data = io.BytesIO()
        with tarfile.open(fileobj=data, mode='w:bz2') as archive:
            for name, content in files.items():
                info = tarfile.TarInfo('topkg-1.1.1/' + name)
                info.size = len(content)
                archive.addfile(info, io.BytesIO(content))
        digest = hashlib.sha512(data.getvalue()).hexdigest()
        self.archive = base / 'opam/download-cache/sha512/c3' / digest
        self.archive.parent.mkdir(parents=True)
        self.archive.write_bytes(data.getvalue())
        self.scope.enter_context(patch.multiple(repair, BASE=base, PREFIX=self.prefix, LOCK=self.lock,
                                                ARCHIVE_SHA512=digest))
        self.expected = repair.inventory()
        self.manifest.write_text(json.dumps({'sha256': self.expected, 'prefix': str(self.prefix)}))
        self.scope.enter_context(patch.object(
            repair, 'INVENTORY_SHA256', hashlib.sha256(self.manifest.read_bytes()).hexdigest()))
        self.compiler = self.scope.enter_context(patch.object(repair.subprocess, 'run',
                                                               side_effect=self.fake_compile))

    def fake_compile(self, argv, *, cwd, env, check, pass_fds):
        self.assertTrue(check)
        self.assertEqual(argv[5:13], ['-I', 'src', '-I', 'src-bin', '-I', 'test', '-I', 'src-care'])
        self.assertTrue(os.path.samefile(pass_fds[0], self.lock))
        self.assertTrue(env['BUILD_PATH_PREFIX_MAP'].endswith('_build=' + str(cwd)))
        source = cwd / argv[-1]
        self.assertEqual(source.read_bytes(), b'source')
        ext = '.cmti' if source.suffix == '.mli' else '.cmt'
        source.with_suffix(ext).write_bytes(b'pinned')
        (cwd / argv[-2]).write_bytes(b'interface')

    def invoke(self, *options):
        repair.main(['--inventory', str(self.manifest), '--stage-parent', str(self.stage), *options])

    def drift(self):
        for ext in ('.cmt', '.cmti'):
            (self.src / ('topkg' + ext)).write_bytes(b'original')

    def test_rebuild_preserves_original_and_repeat_skips_archive(self):
        self.drift()
        self.invoke('--check-inputs')
        self.assertFalse(self.stage.exists())
        self.compiler.assert_not_called()
        self.invoke()
        self.assertEqual(self.compiler.call_count, 40)
        self.assertEqual(repair.inventory(), self.expected)
        stage, = self.stage.iterdir()
        saved = stage / 'initial-annotations'
        self.assertEqual(sorted(p.name for p in saved.iterdir()), ['topkg.cmt', 'topkg.cmti'])
        self.assertTrue(all(p.read_bytes() == b'original' for p in saved.iterdir()))
        receipt = json.loads((stage / 'comparison.json').read_text())
        self.assertEqual(receipt['matches'], len(self.expected))
        self.assertFalse(receipt['full_port_complete'])
        self.assertFalse(receipt['proof_acceptance'])
        self.archive.unlink()
        self.invoke()
        self.assertEqual(list(self.stage.iterdir()), [stage])
        self.assertEqual(self.compiler.call_count, 40)

    def test_reject_other_drift_or_extra_or_missing_file(self):
        self.drift()
        path = self.src / 'topkg.cmi'
        path.write_bytes(b'changed')
        with self.assertRaises(ValueError):
            self.invoke()
        path.unlink()
        with self.assertRaises(ValueError):
            self.invoke()
        path.write_bytes(b'interface')
        (self.src / 'other.cmt').write_bytes(b'other')
        with self.assertRaises(ValueError):
            self.invoke()
        self.compiler.assert_not_called()
        self.assertFalse(self.stage.exists())

    def test_untrusted_manifest_or_source_stops_before_compile(self):
        self.drift()
        self.archive.write_bytes(b'invalid')
        with self.assertRaisesRegex(ValueError, 'sha512'):
            self.invoke()
        self.manifest.write_text('{}')
        with self.assertRaisesRegex(ValueError, 'inventory.json'):
            self.invoke()
        self.compiler.assert_not_called()

    def test_inherited_lock_verified_and_retained(self):
        with self.lock.open('w') as guard, self.manifest.open('r') as other:
            fcntl.flock(guard, fcntl.LOCK_EX | fcntl.LOCK_NB)
            with self.assertRaises(ValueError):
                self.invoke('--lock-fd', str(other.fileno()))
            self.invoke('--lock-fd', str(guard.fileno()))
            with self.assertRaises(BlockingIOError):
                self.invoke()
        self.compiler.assert_not_called()

    def test_invalid_output_leaves_switch_untouched(self):
        self.drift()
        before = repair.inventory()

        def corrupt(*args, **kwargs):
            self.fake_compile(*args, **kwargs)
            (kwargs['cwd'] / 'src/topkg.cmti').write_bytes(b'wrong')

        self.compiler.side_effect = corrupt
        with self.assertRaisesRegex(ValueError, 'topkg.cmti'):
            self.invoke()
        self.assertEqual(repair.inventory(), before)

    def test_rollback_on_second_replace(self):
        self.drift()
        before = repair.inventory()
        replace = os.replace

        def fail_second(source, destination):
            if Path(source).name == 'topkg.cmti':
                raise OSError('second replacement')
            replace(source, destination)

        with patch.object(repair.os, 'replace', side_effect=fail_second):
            with self.assertRaisesRegex(OSError, 'second replacement'):
                self.invoke()
        self.assertEqual(repair.inventory(), before)
        stage, = self.stage.iterdir()
        self.assertFalse((stage / 'comparison.json').exists())
        self.assertEqual(len(list((stage / 'initial-annotations').iterdir())), 2)

    def test_linked_destination_rejected(self):
        self.drift()
        path = self.src / 'topkg.cmti'
        target = self.prefix / 'external'
        path.rename(target)
        path.symlink_to(target)
        with self.assertRaisesRegex(ValueError, 'regular annotation'):
            self.invoke()
        self.assertTrue(path.is_symlink())
        self.assertEqual(target.read_bytes(), b'original')


if __name__ == '__main__':
    unittest.main()
