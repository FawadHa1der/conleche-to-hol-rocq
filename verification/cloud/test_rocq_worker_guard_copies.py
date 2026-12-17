"""Entirely synthetic retries, audit, locks and publication map. No Git subprocesses."""
from contextlib import ExitStack
import fcntl
import gzip
import io
import os
from pathlib import Path
import tarfile
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import rocq_worker_guard_copies as g
import rocq_superseded_copies as earlier
from rocq_diagnostic_archive import digest, encode, parse, need
from test_rocq_staged_sources import checked_tree


def summary(path, reused, new, total):
    row = dict(origin=str(path), plan_modules=total, copied_original_compiles=reused,
               verified_successful_compiles=reused+new, missing_success_markers=total-reused-new)
    return encode(dict(origins=[row],proof_job_run=False,**g.FLAGS))


def wait(raw, code):
    return encode(dict(kind='linux-driver-waitpid',wait_status=code*256,exit_code=code,
                       signal=None,result_sha256=digest(raw),**g.FLAGS))


class WorkerObjects(unittest.TestCase):
    def setUp(self):
        stack = ExitStack()
        self.addCleanup(stack.close)
        self.base = Path(stack.enter_context(TemporaryDirectory())).resolve()
        self.old = 'agua-worker-nstr-entry-v1'
        self.new = 'agua-worker-nstr-entry-v2'
        self.lock = self.base/'lock'
        self.lock.touch()
        self.published = {}
        stack.enter_context(patch.multiple(g,BASE=self.base,DEFAULT_LOCK=self.lock,AUDIT='old',
            AUDIT_MODULES=2,AUDIT_INPUTS=4,AUDIT_ROOTS=1,committed=self.committed))
        stack.enter_context(patch.object(earlier,'BASE',self.base))
        self.audit = self.base/g.AUDIT
        self.audit.mkdir()
        self.anchor()
        buf = io.BytesIO()
        with tarfile.open(mode='w',fileobj=buf) as tar:
            item = tarfile.TarInfo('base')
            item.type = tarfile.DIRTYPE
            tar.addfile(item)
        raw = gzip.compress(buf.getvalue())
        stack.enter_context(patch.object(g.retry,'V4',self.publish(g.BASE_ARCHIVE,raw)))
        base = g.retry.read_base(raw)[1]
        pins = {}
        self.trees = {}
        for name in (self.old,self.new):
            root = self.base/name
            tree = self.trees[name] = checked_tree(root)
            g.retry.reconstruct(self.base,name,tree)
            for m in ('Reuse','Another','Fresh'):
                (root/(m+'.vo')).write_bytes(m.encode())
            stamp = tree[''].mtime
            os.utime(root,ns=(stamp,stamp))
            data = g.retry.pack_bytes(base,g.retry.V4,name,tree)
            stats = g.retry.validate(name,tree)
            rec = dict(stats,archive_bytes=len(data),base_sha256=g.retry.V4,
                       archive_sha256=self.publish(g.EVIDENCE/name/'build.retry.xz',data))
            docs = {'archive.json':encode(rec),'check-origins.log':summary(root,2,1,5),
                    'driver-exit.json':wait(tree['result.json'].data,1)}
            pins[name] = {k:self.publish(g.EVIDENCE/name/k,b) for k,b in docs.items()}
        targets = {self.old:digest(self.published[g.EVIDENCE/self.old/'build.retry.xz'])}
        stack.enter_context(patch.object(g,'CANDIDATES',targets))
        self.manifest = dict(schema=1, audit=g.AUDIT, current=self.new, pins=pins,
                             superseded=targets, **g.FLAGS)
        self.pin = self.publish(g.MANIFEST,encode(self.manifest))
        stack.enter_context(patch.object(g,'MANIFEST_PIN',self.pin))
        self.plan = g.execute('plan',self.pin)
        self.sha = self.publish(g.PLAN,encode(self.plan)+b'\n')
        self.copy = self.base/self.old/'Another.vo'
        self.before = g.retry.scan(self.base/self.old,objects=True)
        self.active = g.retry.scan(self.base/self.new,objects=True)

    def committed(self, path, pin):
        data = self.published[path]
        need(digest(data)==pin,'uncommitted fixture data')
        return data

    def publish(self, path, data):
        self.published[path] = data
        return digest(data)

    def anchor(self):
        modules = ['Reuse','Another']
        inputs = {}
        for m in modules:
            for suffix, payload in [('.v',(m+' source').encode()),('.vo',m.encode())]:
                file = self.audit/(m+suffix)
                file.write_bytes(payload)
                inputs[str(file)] = digest(payload)
        receipt = encode(dict(command=['/mock/coqchk','-o','-R','.','ConLeche','ConLeche.Another'],
            cwd=str(self.audit),inputs=inputs,status='command_passed_not_proof_accepted',failure=None,
            exit_code=0,**g.FLAGS))
        path = self.audit/'evidence'/'attempt'/'receipt.json'
        path.parent.mkdir(parents=True)
        path.write_bytes(receipt)
        ref = dict(receipt=str(path),receipt_sha256=digest(receipt))
        raw = encode(dict(status='recursive_kernel_checked_not_correspondence_accepted',
                          recursive_kernel_checked=True,compile_only=False,partial_certificate_issued=False,
                          assumption_categories=dict.fromkeys(g.CATEGORIES,'empty'),
                          kernel_receipt=ref,commands=[ref],reused_modules=modules,
                          failed_modules={},blocked_modules={},compiled_modules=[],**g.FLAGS))
        (self.audit/'result.json').write_bytes(raw)
        docs = {'kernel-receipt.json':receipt,'check-origins.log':summary(self.audit,2,0,2),
                'inspect-finish.log':b'fixture','driver-exit.json':wait(raw,0)}
        pins = {k:self.publish(g.EVIDENCE/g.AUDIT/k,v) for k,v in docs.items()}
        replacement = patch.object(g,'AUDIT_PINS',pins)
        replacement.start()
        self.addCleanup(replacement.stop)

    def update(self,action='retire',only=None):
        return g.execute(action,self.pin,self.sha,True,only)

    def test_roundtrip_retains_direct_input_and_all_staged_sources(self):
        self.assertEqual(set(self.plan['copies'][self.old]),{'Another.vo'})
        self.assertEqual(g.execute('retire',self.pin,self.sha)['changes'],{self.old:1})
        self.assertTrue(self.copy.exists())
        result = self.update()
        self.assertFalse(result['proof_acceptance'] or result['full_port_complete'])
        self.assertFalse(self.copy.exists())
        self.assertEqual(g.retry.scan(self.base/self.old)[0],self.before[0])
        self.assertTrue((self.base/self.old/'Reuse.vo').exists())
        self.assertTrue((self.base/self.old/'Fresh.vo').exists())
        self.assertEqual(g.retry.scan(self.base/self.new,objects=True),self.active)
        self.assertEqual(self.update()['bytes'],0)
        self.update('restore',self.old)
        self.assertEqual(g.retry.scan(self.base/self.old,objects=True),self.before)
        self.assertEqual(g.execute('plan',self.pin), self.plan)
        self.assertFalse(os.path.samefile(self.copy,self.audit/'Another.vo'))

    def test_successor_can_have_failures_but_must_recheck_coverage(self):
        (self.base/self.new/'Another.vo').write_bytes(b'changed')
        with self.assertRaises(ValueError):
            self.update()
        self.assertTrue(self.copy.exists())
        with patch.object(g,'current_objects',return_value={}), self.assertRaisesRegex(
                ValueError,'missing later compiler coverage'):
            self.update()

    def test_recovery_does_not_need_later_working_directory(self):
        self.update()
        (self.base/self.new).rename(self.base/'retired-later')
        self.assertEqual(self.update('restore')['changes'],{self.old:1})
        self.assertEqual(self.before,g.retry.scan(self.base/self.old,objects=True))

    def test_protected_names_and_explicit_newer_build(self):
        for name in [g.AUDIT,self.new,'../other','agua-worker-copy-loop-v4']:
            with self.assertRaises(ValueError):
                self.update(only=name)
        with patch.object(g,'PROTECTED',{self.old}), self.assertRaises(ValueError):
            self.update()
        wrong = self.publish(g.MANIFEST,encode(dict(self.manifest,current=self.old)))
        with self.assertRaisesRegex(ValueError,'unreviewed manifest hash'):
            g.execute('plan',wrong)
        with patch.object(g,'MANIFEST_PIN',wrong), self.assertRaisesRegex(ValueError,'later'):
            g.execute('plan',wrong)
        self.assertTrue(self.copy.exists())

    def test_changed_archive_sidecars_or_plan(self):
        keys = [g.BASE_ARCHIVE,g.PLAN,g.MANIFEST]
        for name in (self.old,self.new):
            keys.extend(g.EVIDENCE/name/k for k in (*g.SIDECARS,'build.retry.xz'))
        keys.extend(g.EVIDENCE/g.AUDIT/k for k in g.AUDIT_PINS)
        for path in keys:
            old = self.published[path]
            with self.subTest(path=path), self.assertRaises(ValueError):
                self.published[path] = old+b'extra'
                self.update()
            self.published[path] = old
        self.assertTrue(self.copy.exists())

    def test_no_aliased_objects(self):
        alias = self.base/'alias'
        os.link(self.copy,alias)
        with self.assertRaises(ValueError):
            self.update()
        self.copy.unlink()
        self.copy.symlink_to(alias)
        with self.assertRaises(ValueError):
            self.update('restore')

    def test_interrupted_retire_repaired_by_restore(self):
        self.copy.unlink()
        self.assertEqual(self.update('restore')['changes'],{self.old:1})
        self.assertEqual(g.retry.scan(self.base/self.old,objects=True),self.before)

    def test_bad_anchor_source(self):
        (self.audit/'Another.v').write_bytes(b'changed')
        with self.assertRaisesRegex(ValueError,'audit source differs'):
            self.update()
        self.assertTrue(self.copy.exists())

    def test_bad_audit_or_changed_recovery_object(self):
        path = self.audit/'Another.vo'
        path.write_bytes(b'other')
        with self.assertRaisesRegex(ValueError,'audit object differs'):
            self.update()
        path.write_bytes(b'Another')
        (self.audit/'result.json').write_bytes(b'{}')
        with self.assertRaisesRegex(ValueError,'wrong final status'):
            self.update()
        self.assertTrue(self.copy.exists())

    def test_missing_direct_input_is_never_recreated(self):
        (self.base/self.old/'Reuse.vo').unlink()
        with self.assertRaisesRegex(ValueError,'missing, extra or altered compiler object'):
            self.update('restore')

    def test_recovery_probe_prevents_removal(self):
        with patch.object(g,'roundtrip',side_effect=OSError('probe failed')), self.assertRaises(OSError):
            self.update()
        self.assertTrue(self.copy.exists())

    def test_recovery_locks(self):
        with self.lock.open('rb') as f:
            fcntl.flock(f,fcntl.LOCK_EX)
            with self.assertRaises(BlockingIOError):
                self.update()
        with g.directory(self.base) as native:
            fcntl.flock(native,fcntl.LOCK_EX)
            with self.assertRaises(BlockingIOError):
                self.update()

    def test_limit_restore_to_missing_targets(self):
        self.update()
        original = earlier.restore_one
        def compete(staging, fd, leaf, attrs, payload):
            self.copy.write_bytes(b'new file')
            original(staging,fd,leaf,attrs,payload)
        with patch.object(earlier,'restore_one',compete), self.assertRaises(FileExistsError):
            self.update('restore')
        self.assertEqual(self.copy.read_bytes(),b'new file')


if __name__ == '__main__':
    unittest.main()
