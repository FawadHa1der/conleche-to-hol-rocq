"""Private temporary repositories and builds only. No proof commands."""
from contextlib import ExitStack
import fcntl
import os
from pathlib import Path
import subprocess
import tarfile
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import rocq_refused_copies as r


def save(file, value):
    file.parent.mkdir(parents=True, exist_ok=True)
    file.write_bytes(value if isinstance(value, bytes) else r.encode(value))
    return r.digest(file.read_bytes())


class RefusedCopies(unittest.TestCase):
    def setUp(self):
        stack = ExitStack()
        self.addCleanup(stack.close)
        self.tmp = Path(stack.enter_context(TemporaryDirectory())).resolve()
        self.repo = self.tmp / 'repo'
        self.repo.mkdir()
        self.base = self.tmp / 'native'
        (self.base / 'recovery').mkdir(parents=True)
        stack.enter_context(patch.multiple(r, BASE=self.base, REPO=self.repo, DEFAULT_LOCK=self.tmp / 'lock',
                                            ORIGINS=dict.fromkeys(r.ORIGINS, 1), PINS={}))
        r.DEFAULT_LOCK.touch()
        self.old = self.base / r.OLD
        self.ok = self.base / r.OK
        self.make(r.OLD)
        self.make(r.OK)
        self.git('init', '-q')
        self.commit()
        self.index = r.execute('plan')
        self.path = self.repo / r.INDEX
        self.pin = save(self.path, r.encode(self.index) + b'\n')
        self.commit()

    def git(self, *args):
        subprocess.run(['git', '-c', 'user.name=Fixture', '-c', 'user.email=fixture@example.invalid',
                        *args], cwd=self.repo, check=True, env={'HOME': str(self.tmp), 'PATH': '/usr/bin:/bin',
                                                           'GIT_CONFIG_NOSYSTEM': '1'})

    def commit(self):
        self.git('add', '.')
        self.git('commit', '-qm', 'fixture')

    def make(self, name):
        good = name == r.OK
        d = self.base / name
        e = self.repo / r.EVIDENCE / name
        launch = save(e / 'launch-tool-return.json', dict(result=dict(session_id=34)))
        save(d / 'identity.json', dict(profile='agua-effects', compile_only=False, origins=[
            dict(path=str(self.base / k)) for k in r.ORIGINS], **r.FLAGS))
        commands = []
        lineage = {}
        inputs = {}
        for n, parent in zip(('A', 'B'), r.ORIGINS):
            obj = n + '.vo'
            source = self.base / parent
            key = save(d / obj, bytes((0, 254)) + n.encode())
            lineage[str(source / obj)] = save(source / obj, (d / obj).read_bytes())
            p = str(source / 'compiled' / (n + '.json'))
            rc = str(source / 'evidence' / n / 'receipt.json')
            lineage[p], lineage[rc] = 'marker', 'original'
            inputs[str(d / obj)] = key
            save(d / 'compiled' / (n + '.json'), dict(kind='reused_successful_linux_compile',
                module=n, object_sha256=key, origin_marker=dict(path=p, sha256=lineage[p]),
                original_compile_receipt=dict(receipt=rc, receipt_sha256=lineage[rc])))
        for i in range(6):
            p = d / 'evidence' / str(i)
            failed = i == 5 and not good
            receipt = dict(cwd=str(d), status='command_passed_not_proof_accepted', exit_code=0,
                           command=['coqchk' if i == 5 else 'coqdep'], expected_outputs=[],
                           inputs=inputs if i == 5 else {}, evidence_files={}, **r.FLAGS)
            if failed:
                receipt.update(status='admission_refused', exit_code=None,
                               failure='RuntimeError: insufficient measured headroom for cap plus reserve',
                               evidence_files={k: save(p / k, {}) for k in ('request.json', 'admission.json')})
            path = p / 'receipt.json'
            commands.append(dict(receipt=str(path), receipt_sha256=save(path, receipt)))
        result = dict(status='recursive_kernel_checked_not_correspondence_accepted' if good else 'failed',
                      commands=commands, compile_only=False, recursive_kernel_checked=good,
                      partial_certificate_issued=False, compiled_modules=[], failed_modules={},
                      reused_modules=['A', 'B'], blocked_modules={}, origin_metadata_and_artifact_hashes=lineage,
                      **r.FLAGS)
        if good:
            result.update(kernel_receipt=commands[-1], assumption_categories=dict.fromkeys('abcd', 'empty'))
        result_sha = save(d / 'result.json', result)
        if good:
            rc = save(e / 'kernel-receipt.json', receipt)
            save(e / 'driver-exit.json', dict(session=34, launch_sha256=launch, observed_wait_code=0,
                                               result_sha256=result_sha, receipt_sha256=rc))
        else:
            save(e / 'terminal-tool-return.json', dict(arguments=dict(session_id=34), result=dict(exit_code=1)))
        with tarfile.open(e / 'build.tar.gz', 'w:gz', format=tarfile.GNU_FORMAT) as out:
            out.add(d, arcname=name, filter=lambda item: None if item.name.endswith('.vo') else item)
        r.PINS[name] = {f.name: r.digest(f.read_bytes()) for f in e.iterdir()}

    def apply(self, action='retire'):
        return r.execute(action, self.pin, True)

    def test_reversible(self):
        original = (self.old / 'A.vo').stat()
        source = (self.ok / 'A.vo').stat()
        self.assertEqual(r.execute('retire', self.pin)['changes'], 2)
        self.assertEqual(self.apply()['changes'], 2)
        self.assertFalse((self.old / 'B.vo').exists())
        self.assertEqual(self.apply()['changes'], 0)
        self.assertEqual(self.apply('restore')['changes'], 2)
        self.assertEqual(self.apply('restore')['changes'], 0)
        self.assertEqual(r.execute('plan'), self.index)
        restored = (self.old / 'A.vo').stat()
        self.assertEqual((restored.st_mode, restored.st_mtime_ns), (original.st_mode, original.st_mtime_ns))
        self.assertTrue(os.path.samestat((self.ok / 'A.vo').stat(), source))
        self.assertFalse(os.path.samestat(restored, source))

    def test_missing_or_changed_index(self):
        with self.assertRaises(ValueError):
            r.execute('retire', '0' * 64, True)
        self.pin = save(self.path, b'{}\n')
        with self.assertRaisesRegex(ValueError, 'Git blob'):
            self.apply()
        self.assertTrue((self.old / 'A.vo').exists())

    def test_active_job(self):
        with r.DEFAULT_LOCK.open('rb') as stream:
            fcntl.flock(stream, fcntl.LOCK_EX)
            with self.assertRaises(BlockingIOError):
                self.apply()

    def test_early_rejection_for_any_mutation(self):
        for path in [self.old / 'B.vo', self.ok / 'B.vo', self.base / list(r.ORIGINS)[1] / 'B.vo',
                     self.old / 'evidence/5/receipt.json', self.ok / 'result.json', self.ok / 'compiled/B.json',
                     self.repo / r.EVIDENCE / r.OLD / 'launch-tool-return.json']:
            with self.subTest(path=path):
                original = path.read_bytes()
                mtime = path.stat().st_mtime_ns
                path.write_bytes(original + b'x')
                with self.assertRaises(ValueError):
                    self.apply()
                self.assertTrue((self.old / 'A.vo').exists())
                path.write_bytes(original)
                os.utime(path, ns=(mtime, mtime))

    def test_links_are_rejected(self):
        with TemporaryDirectory(dir=self.tmp) as td:
            alias = Path(td) / 'alias'
            os.link(self.old / 'B.vo', alias)
            with self.assertRaises(ValueError):
                self.apply()
        victim = self.ok / 'B.vo'
        victim.unlink()
        victim.symlink_to(self.old / 'B.vo')
        with self.assertRaises((ValueError, OSError)):
            self.apply()
        self.assertTrue((self.old / 'A.vo').exists())

    def test_no_clobber_on_concurrent_create(self):
        self.apply()
        original = r.restore_one
        def race(staging, target, leaf, attrs, data):
            (self.old / leaf).write_bytes(b'other')
            original(staging, target, leaf, attrs, data)
        with patch.object(r, 'restore_one', race), self.assertRaises(FileExistsError):
            self.apply('restore')
        self.assertEqual((self.old / 'A.vo').read_bytes(), b'other')
        self.assertEqual(list((self.base / 'recovery').iterdir()), [])

    def test_resume_interrupted_retire(self):
        (self.old / 'A.vo').unlink()
        self.assertEqual(self.apply('restore')['changes'], 1)
        self.assertEqual(r.execute('plan'), self.index)

    def test_unexpected_extra_or_mismatched_source(self):
        (self.old / 'Extra.vo').write_bytes(b'surprise')
        with self.assertRaises(ValueError):
            self.apply()
        self.assertTrue((self.old / 'A.vo').exists())


if __name__ == '__main__':
    unittest.main()
