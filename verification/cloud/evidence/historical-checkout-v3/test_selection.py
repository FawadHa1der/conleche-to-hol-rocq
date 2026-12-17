"""Synthetic inputs only. No live Git or proof directories are read."""
from hashlib import sha256
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import selection as s


class Cases(unittest.TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name).resolve()
        obj = patch.object(s, 'ROOT', self.root)
        obj.start()
        self.addCleanup(obj.stop)
        self.name = 'agua-demo-v1'
        self.archive = s.EVIDENCE + '/' + self.name + '/build.tar.gz'
        self.path = self.root / self.archive
        self.path.parent.mkdir(parents=True)
        self.payload = b'archive fixture'
        self.digest = sha256(self.payload).hexdigest()
        self.entry = ('100644', 'f'*40)
        self.path.write_bytes(self.payload)
        self.side = self.path.with_suffix('.gz.sha256')
        self.side.write_text(self.digest + '  ' + self.archive + '\n')

    def test_scope(self):
        for name in s.PROTECTED | {k+'v1' for k in s.DENY}:
            self.assertFalse(s.eligible(self.archive.replace(self.name,name)), name)
        for value in ['.part-000', '.sha256', '/sub.tar.gz', '\n', '.json']:
            self.assertFalse(s.eligible(self.archive+value))
        for value in ['../demo', '.', '.foo', 'f[1]', 'a b', 'exact*', 'one/two']:
            self.assertFalse(s.eligible(self.archive.replace(self.name,value)))
        self.assertTrue(s.eligible(self.archive))

    def test_predecessors(self):
        for value in [self.archive, str(self.path), './build.tar.gz', 'older/build.tar.gz']:
            refs = set()
            s.extra_paths(refs, [value])
            self.assertEqual(s.choose({self.archive:self.entry}, refs)[0], [])
        self.assertEqual(s.choose({self.archive:self.entry}, set())[0][0]['sha256'], self.digest)

    def test_shapes(self):
        with self.assertRaises(ValueError):
            s.choose({self.archive:('100755',self.entry[1])}, set())
        self.path.chmod(0o700)
        with self.assertRaises(ValueError):
            s.choose({self.archive:self.entry}, set())
        self.path.chmod(0o600)
        self.path.with_name('duplicate').hardlink_to(self.path)
        with self.assertRaises(ValueError):
            s.choose({self.archive:self.entry}, set())

    def test_unsupported(self):
        self.side.rename(self.side.with_suffix('.txt'))
        rows, _, missed = s.choose({self.archive:self.entry},set())
        self.assertEqual((rows,missed),([], [self.archive]))

    def test_bad_pin_or_path(self):
        for data in ['0'*64+'  '+self.archive, self.digest+'  alternate']:
            self.side.write_text(data)
            with self.assertRaises(ValueError):
                s.choose({self.archive:self.entry},set())

    def test_retry(self):
        self.path = self.path.rename(self.path.with_name('build.retry.xz'))
        side = self.path.with_name('verify.json')
        doc = dict(build=self.name, archive_sha256=self.digest, archive_bytes=len(self.payload),
                   compared=True, proof_acceptance=False, full_port_complete=False)
        side.write_text(json.dumps(doc))
        entries = {str(self.path.relative_to(self.root)): self.entry}
        self.assertEqual(s.choose(entries,set())[1], {'retry':1})
        for key in doc:
            side.write_text(json.dumps(dict(doc,**{key:None})))
            with self.assertRaises(ValueError):
                s.choose(entries,set())

    def test_batch(self):
        p = self.path.rename(self.path.with_name('compiled-001-010.tar.gz'))
        side = self.path.with_name('compiled-001-010.json')
        doc = dict(file=p.name,sha256=self.digest,proof_acceptance=False,full_port_complete=False)
        side.write_text(json.dumps(doc))
        entries = {str(p.relative_to(self.root)): self.entry}
        self.assertEqual(s.choose(entries,set())[1],{'batch':1})
        for key in doc:
            side.write_text(json.dumps(dict(doc,**{key:None})))
            with self.assertRaises(ValueError):
                s.choose(entries,set())

    def test_inherited(self):
        build = self.root / 'control'
        attempt = build / 'evidence' / 'a'
        attempt.mkdir(parents=True)
        doc = dict(failure=None, exit_code=0, status='command_passed_not_proof_accepted',
                   command=['coqc'], inputs={str(self.path):self.digest}, outputs={}, expected_outputs=[],
                   cwd=str(build))
        receipt = attempt / 'receipt.json'
        receipt.write_text(json.dumps(doc))
        pin = lambda p:sha256(p.read_bytes()).hexdigest()
        step = dict(doc, attempt=str(attempt), receipt_sha256=pin(receipt))
        result = build / 'knot-result.json'
        result.write_text(json.dumps(dict(commands=[step])))
        args = [('control','knot', pin(result))]
        rows, refs = s.inherited(args,self.root)
        self.assertIn(self.archive,refs)
        self.assertEqual(rows['control']['inputs'],1)
        receipt.write_text('bad receipt')
        with self.assertRaises(ValueError):
            s.inherited(args,self.root)
        result.write_text('bad result')
        with self.assertRaises(ValueError):
            s.inherited(args,self.root)


    def test_metadata(self):
        os.utime(self.path, ns=(100, 500))
        before = self.path.stat()
        diagnostics, bindings = {}, {}
        s.choose({self.archive:self.entry}, set(), diagnostics, bindings)
        self.assertEqual(bindings, {self.archive+'.sha256': s.oid(self.side.read_bytes())})
        self.assertEqual(diagnostics[self.archive]['mtime_ns'], before.st_mtime_ns)
        self.assertEqual(self.path.stat().st_atime_ns, before.st_atime_ns)
        self.assertEqual(diagnostics[self.archive]['allocated_bytes'], before.st_blocks*512)
        with patch.object(s.os, 'listxattr', return_value=['user.foo']):
            self.assertRaises(ValueError, s.choose, {self.archive:self.entry}, set())
        with self.assertRaises(ValueError):
            with s.local_file(self.path, payload=True):
                os.utime(self.path, ns=(123, 456))

    def test_bound_source_changed_or_aliased(self):
        current = self.side.read_bytes()
        original = self.side.rename(self.side.with_suffix('.saved'))
        self.side.symlink_to(original)
        self.assertRaises(ValueError, s.choose, {self.archive:self.entry}, set())
        self.side.unlink()
        self.side.write_bytes(current)
        bindings = {self.archive+'.sha256':'a'*40}
        self.assertRaises(ValueError, s.choose, {self.archive:self.entry}, set(), {}, bindings)

    def test_referenced_options_and_prior(self):
        for value in (str(self.path), self.archive, self.path.name):
            refs = set()
            s.extra_paths(refs, ['--archive=' + value])
            self.assertTrue(s.referenced(self.archive, refs))
        missing = self.archive + '.tar.zst'
        self.assertEqual(s.choose({missing:self.entry}, {missing})[0], [])

    def test_no_git_environment_overrides(self):
        with patch.dict(os.environ, GIT_DIR='/other', GIT_INDEX_FILE='/other',
                        GIT_NO_LAZY_FETCH='0', GIT_ALLOW_PROTOCOL='https'):
            call = s.git_call('status')
        self.assertNotIn('GIT_DIR', call['env'])
        self.assertNotIn('GIT_INDEX_FILE', call['env'])
        self.assertIn('--no-replace-objects', call['args'])
        self.assertEqual(call['env']['GIT_NO_LAZY_FETCH'], '1')
        self.assertEqual(call['env']['GIT_ALLOW_PROTOCOL'], '')

    def test_legacy_archive(self):
        p = self.path.rename(self.path.with_name('build.retry.xz'))
        pub = p.with_name('archive.json')
        key = p.relative_to(self.root).as_posix()
        entries = {key:self.entry}
        doc = dict(build=self.name, archive_sha256=self.digest, archive_bytes=len(self.payload),
                   base_sha256=s.BASE_SHA, compared=True, proof_acceptance=False, full_port_complete=False)
        self.assertEqual(s.choose(entries,set())[2], [key])
        for field in doc:
            pub.write_text(json.dumps({k:v for k,v in doc.items() if k != field}))
            self.assertEqual(s.choose(entries,set())[2], [key])
            pub.write_text(json.dumps(dict(doc, **{field:None})))
            self.assertRaises(ValueError, s.choose, entries, set())
        pub.write_text(json.dumps(doc))
        self.assertEqual(s.choose(entries,set())[1], {'legacy-archive':1})
        # A conflicting current verifier must not fall back to the older record.
        pub.with_name('verify.json').write_text(json.dumps(dict(doc, compared=False)))
        self.assertRaises(ValueError, s.choose, entries, set())

    def test_legacy_summary(self):
        name = sorted(s.EARLY)[0]
        p = self.path.parent.with_name(name) / 'build.retry.xz'
        p.parent.mkdir()
        p.write_bytes(self.payload)
        pub = p.parent.with_name('rocq-retry-archive-v1') / 'summary.json'
        pub.parent.mkdir()
        retries = [dict(build=k, archive_sha256=self.digest, archive_bytes=len(self.payload),
                        full_archive_equal=True, compared=True, proof_acceptance=False,
                        full_port_complete=False) for k in sorted(s.EARLY)]
        doc = dict(base_sha256=s.BASE_SHA, retries=retries, proof_acceptance=False,
                   full_port_complete=False)
        key = p.relative_to(self.root).as_posix()
        entries = {key:self.entry}
        pub.write_text(json.dumps(doc))
        bindings = {}
        self.assertEqual(s.choose(entries,set(), {}, bindings)[1], {'legacy-summary':1})
        self.assertEqual(bindings, {pub.relative_to(self.root).as_posix():s.oid(pub.read_bytes())})
        for d in (dict(doc, retries=retries[:-1]), dict(doc, base_sha256='0'*64),
                  dict(doc, proof_acceptance=True), dict(doc, full_port_complete=True)):
            pub.write_text(json.dumps(d))
            self.assertRaises(ValueError, s.choose, entries, set())
        for field in ('archive_sha256','archive_bytes','compared','full_archive_equal'):
            first = retries[0]
            pub.write_text(json.dumps(dict(doc, retries=[dict(first, **{field:False})]+retries[1:])))
            self.assertRaises(ValueError, s.choose, entries, set())
            pub.write_text(json.dumps(dict(doc, retries=[{k:v for k,v in first.items() if k != field}]+retries[1:])))
            self.assertEqual(s.choose(entries,set())[2], [key])


if __name__=='__main__':
    unittest.main()
