"""Synthetic archive and marker checks without invoking Rocq."""
import io
import json
from pathlib import Path
import tarfile
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
import restore_rocq_origins as r


class TestRestore(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory(dir=r.BASE)
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.stage = self.root / 'stage'
        self.stage.mkdir()

    def archive(self, files):
        p = self.root / 'archive.tar.gz'
        with tarfile.open(p, mode='w:gz') as a:
            for name, item in files:
                t = tarfile.TarInfo(name)
                if type(item) == bytes:
                    t.size = len(item)
                    a.addfile(t, io.BytesIO(item))
                else:
                    t.type = item[0]
                    t.linkname = item[1]
                    a.addfile(t)
        return [p], r.sha(p)

    def test_changes_refused(self):
        paths, _ = self.archive([('foo/a', b'data')])
        with self.assertRaises(ValueError):
            r.unpack(self.stage, 'known', 'foo', paths, '0'*64)

    def test_traversal(self):
        for name in ('/tmp/traversal', 'foo/../../bad', 'foo/../bad', 'foo//bad', 'foo/./bad'):
            with self.assertRaises(ValueError):
                r.unpack(self.stage,'known','foo',*self.archive([(name,b'data')]))
        self.assertFalse((self.root/'bad').exists())

    def test_links_rejected(self):
        for kind in (tarfile.LNKTYPE, tarfile.SYMTYPE):
            with self.assertRaises(ValueError):
                r.unpack(self.stage,'known','foo',*self.archive([('foo/a',(kind,'/tmp/bad'))]))

    def test_duplicates_rejected(self):
        with self.assertRaises(FileExistsError):
            r.unpack(self.stage,'known','foo',*self.archive([('foo/q', b'first'), ('foo/q', b'other')]))
        self.assertEqual((self.stage/'known/q').read_bytes(), b'first')

    def test_split_archive_and_root_filter(self):
        paths, h = self.archive([('other/q', b'ignored'), ('foo/folder/app.py', b'raise Exception()')])
        data = paths[0].read_bytes()
        for i in range(2):
            (self.root/f'p{i}').write_bytes(data[:7] if i==0 else data[7:])
        r.unpack(self.stage, 'known', 'foo', [self.root/'p0', self.root/'p1'], h)
        self.assertEqual((self.stage/'known/folder/app.py').read_bytes(), b'raise Exception()')
        self.assertFalse((self.stage/'known/q').exists())

    def test_bad_name_rejected(self):
        with self.assertRaises(ValueError):
            r.unpack(self.stage, 'known', 'foo', *self.archive([('bar/a', b'bad')]))

    def test_no_directory_prefix(self):
        r.unpack(self.stage, 'known', None, *self.archive([('A.v', b'code'), ('folder/q', b'log')]))
        self.assertEqual((self.stage/'known/A.v').read_bytes(), b'code')
        self.assertEqual((self.stage/'known/folder/q').read_bytes(), b'log')

    def lineage(self, wrong=False, omit=False):
        src, obj = b'proof source', b'opaque serialized object'
        sd, od = r.digest(src),r.digest(obj)
        old = r.BASE / 'old'
        receipt = dict(cwd=str(old),inputs={str(old/'A.v'):sd, str(old/'identity.json'):r.digest(b'{}')},
                       outputs={str(old/'A.vo'):od},evidence_files={'command.log':r.digest(b'child log')})
        raw = json.dumps(receipt).encode()
        marker = dict(source_sha256=sd,object_sha256=od,
                      original_compile_receipt=dict(receipt=str(old/'evidence/receipt.json'),receipt_sha256=r.digest(raw)))
        modules = dict(modules=dict(A=dict(sha256=sd)))
        for name in ('old','retry'):
            d = self.stage/name
            d.mkdir()
            (d/'source-plan.json').write_text(json.dumps(modules))
            if name != 'old' or not omit:
                (d/'identity.json').write_text('{}')
        d=self.stage/'old'
        (d/'evidence').mkdir()
        (d/'evidence/receipt.json').write_bytes(raw)
        (d/'evidence/command.log').write_bytes(b'child log')
        (d/'A.vo').write_bytes(b'corrupt' if wrong else obj)
        d=self.stage/'retry'
        (d/'compiled').mkdir()
        (d/'compiled/A.json').write_text(json.dumps(marker))
        (d/'A.v').write_bytes(src)
        return src,obj

    def test_promote_omitted_object(self):
        src,obj=self.lineage()
        r.verify_inputs(self.stage, ['retry'])
        self.assertEqual((self.stage/'old/A.v').read_bytes(),src)
        self.assertEqual((self.stage/'retry/A.vo').read_bytes(),obj)

    def test_missing_control_not_promoted(self):
        self.lineage(omit=True)
        with self.assertRaises((FileNotFoundError,ValueError)):
            r.verify_inputs(self.stage, ['retry'])
        self.assertFalse((self.stage/'old/identity.json').exists())

    def test_corrupt_object(self):
        self.lineage(wrong=True)
        with self.assertRaises((FileNotFoundError,ValueError)):
            r.verify_inputs(self.stage, ['retry'])
        self.assertFalse((self.stage/'retry/A.vo').exists())

    def test_catalog_digest_and_paths(self):
        with patch.object(r, 'EV', Path(__file__).resolve().parent / 'evidence'):
            self.assertEqual(len(list(r.standard('main'))),16)
            self.assertEqual(len(list(r.standard('agua'))),33)
            self.assertEqual(len(list(r.continuation_agua())), 3)

    def batch(self, start, item, *, extra=None, **changes):
        folder = self.root / r.DRIVER
        folder.mkdir(exist_ok=True)
        name = f'compiled-{start:04d}-{start:04d}'
        marker = dict(module=item, kind='compiled', receipt=str(r.BASE / r.DRIVER / 'evidence/receipt.json'),
                      full_port_complete=False, proof_acceptance=False)
        entries = [(f'compiled/{item}.json', json.dumps(marker).encode()), (item + '.vo', b'object')]
        if extra:
            entries.append((extra, b'bad'))
        paths, sha = self.archive([(r.DRIVER + '/' + p, b) for p,b in entries])
        archive = paths[0].rename(folder / (name + '.tar.gz'))
        row = dict(build=str(r.BASE / r.DRIVER), start=start, end=start, last=item,
                   file=archive.name, files=len(entries), sha256=sha, plan_sha256='plan',
                   recursive_kernel_checked=False, proof_acceptance=False, full_port_complete=False,
                   new_compiles=1, reused=0)
        (folder / (name + '.json')).write_text(json.dumps(row | changes))
        return archive

    def batches(self):
        with patch.object(r, 'EV', self.root), patch.object(r, 'driver_order', return_value=(['B','A','C'], 'plan')):
            return r.restore_batches(self.stage)

    def test_contiguous_prefix(self):
        self.batch(1, 'B')
        self.batch(2, 'A')
        self.assertEqual(self.batches(), ['B', 'A'])

    def test_batch_gap(self):
        self.batch(1, 'B')
        self.batch(3, 'C')
        with self.assertRaisesRegex(ValueError, 'discontinuous'):
            self.batches()

    def test_batch_without_manifest(self):
        self.batch(1, 'B').with_suffix('').with_suffix('.json').unlink()
        with self.assertRaisesRegex(ValueError, 'unpaired'):
            self.batches()

    def test_batch_extra_marker(self):
        self.batch(1, 'B', extra='compiled/A.json')
        with self.assertRaisesRegex(ValueError, 'wrong compiler markers'):
            self.batches()

    def test_batch_wrong_position(self):
        self.batch(1, 'A', last='B')
        with self.assertRaisesRegex(ValueError, 'wrong compiler markers'):
            self.batches()

    def test_batch_wrong_object(self):
        self.batch(1, 'B', extra='A.vo')
        with self.assertRaisesRegex(ValueError, 'wrong compiler markers'):
            self.batches()

    def test_batch_bad_counts(self):
        self.batch(1, 'B', new_compiles=0, reused=1)
        with self.assertRaisesRegex(ValueError, 'wrong compiler batch counts'):
            self.batches()

    def test_batch_bad_plan(self):
        self.batch(1, 'B', plan_sha256='other')
        with self.assertRaisesRegex(ValueError, 'metadata differs'):
            self.batches()

    def test_batch_different_bytes(self):
        self.batch(1, 'B').write_bytes(b'changed')
        with self.assertRaises(ValueError):
            self.batches()

    def test_batch_false_credit(self):
        self.batch(1, 'B', recursive_kernel_checked=True)
        with self.assertRaisesRegex(ValueError, 'invalid'):
            self.batches()

    def retry(self, *, suffix=('B',), build=None):
        parent, name = r.RETRIES
        if build:
            parent, name = r.DRIVER, build
        for d in (parent, name):
            (self.stage / d / 'compiled').mkdir(parents=True)
        marker = dict(module='A', kind='compiled', proof_acceptance=False, full_port_complete=False,
                      source_sha256='src', object_sha256='obj', dependencies={})
        original = dict(receipt=str(r.BASE / r.DRIVER / 'evidence/receipt.json'), receipt_sha256='first')
        parent_file = Path(parent, 'compiled/A.json')
        ref = original if parent == r.DRIVER else dict(original_compile_receipt=original,
                                                      kind='reused_successful_linux_compile')
        (self.stage / parent_file).write_text(json.dumps(marker | ref))
        origin = dict(path=str(r.BASE / parent_file), sha256=r.sha(self.stage / parent_file))
        child = marker | dict(kind='reused_successful_linux_compile', origin_marker=origin,
                              original_compile_receipt=original)
        folder = self.stage / name
        (folder / 'compiled/A.json').write_text(json.dumps(child))
        for mod in suffix:
            compiled = marker | dict(module=mod, receipt=str(r.BASE / name / 'evidence/receipt.json'))
            (folder / 'compiled' / (mod + '.json')).write_text(json.dumps(compiled))
            (folder / (mod + '.vo')).write_bytes(b'object')

        def verify():
            with patch.object(r, 'driver_order', return_value=(['A', 'B', 'C'], 'plan')):
                return r.retry_prefix(self.stage, name, parent, ['A'])
        return folder, verify

    def test_partial_retry(self):
        _, verify = self.retry()
        self.assertEqual(verify(), ['A', 'B'])

    def test_complete_retry(self):
        _, verify = self.retry(suffix=('B', 'C'))
        self.assertEqual(verify(), ['A', 'B', 'C'])

    def test_copy_only_retry(self):
        _, verify = self.retry(build=r.RETRIES[0], suffix=())
        self.assertEqual(verify(), ['A'])

    def test_copy_only_retry_cannot_compile(self):
        _, verify = self.retry(build=r.RETRIES[0])
        with self.assertRaisesRegex(ValueError, 'wrong new compiler outputs'):
            verify()

    def test_retry_gap(self):
        _, verify = self.retry(suffix=('C',))
        with self.assertRaisesRegex(ValueError, 'invalid compiler prefix'):
            verify()

    def test_retry_wrong_object_set(self):
        folder, verify = self.retry()
        (folder / 'B.vo').rename(folder / 'A.vo')
        with self.assertRaisesRegex(ValueError, 'wrong new compiler outputs'):
            verify()

    def test_retry_mismatched_parent_or_original_receipt(self):
        folder, verify = self.retry()
        path = folder / 'compiled/A.json'
        marker = json.loads(path.read_bytes())
        for change in (dict(origin_marker=marker['origin_marker'] | {'sha256': 'other'}),
                       dict(original_compile_receipt=marker['original_compile_receipt'] | {'receipt_sha256': 'other'}),
                       dict(dependencies={'Other': {}}), dict(source_sha256='other'), dict(object_sha256='other')):
            path.write_text(json.dumps(marker | change))
            with self.assertRaisesRegex(ValueError, 'different reused marker'):
                verify()

    def test_retry_claims_copied_object_as_new(self):
        folder, verify = self.retry()
        path = folder / 'compiled/A.json'
        marker = json.loads(path.read_bytes())
        marker.pop('original_compile_receipt')
        path.write_text(json.dumps(marker | dict(kind='compiled', receipt=str(r.BASE / folder.name / 'receipt.json'))))
        with self.assertRaisesRegex(ValueError, 'wrong compiler origin'):
            verify()

    def test_coqdep_order_is_bound_to_index_receipt_and_log(self):
        folder = self.stage / r.DRIVER
        folder.mkdir()
        original = r.BASE / r.DRIVER
        def save(file, obj):
            p = folder / file
            p.write_text(json.dumps(obj))
            return r.sha(p)
        plan = save('source-plan.json', dict(order=['A','B'], modules={'B':dict(imports=[]),'A':dict(imports=['B'])}))
        log = folder / 'command.log'
        log.write_bytes(b'B.v A.v\n')
        ref = save('receipt.json', dict(cwd=str(original), status='command_passed_not_proof_accepted',
                   command=['coqdep','-sort','-R','.','ConLeche','A.v','B.v'], exit_code=0,
                   inputs={str(original / 'source-plan.json'):plan}, evidence_files={'command.log':r.sha(log)}))
        index = save('coqdep.json', dict(order=['B','A'],receipt=str(original / 'receipt.json'),receipt_sha256=ref))
        with patch.object(r, 'COQDEP_SHA', index):
            self.assertEqual(r.driver_order(folder), (['B','A'], plan))
            log.write_bytes(b'A.v B.v\n')
            with self.assertRaisesRegex(ValueError, 'coqdep log differs'):
                r.driver_order(folder)
            (folder / 'receipt.json').write_text('{}')
            with self.assertRaisesRegex(ValueError, 'receipt.json'):
                r.driver_order(folder)
            (folder / 'coqdep.json').write_text('{}')
            with self.assertRaisesRegex(ValueError, 'coqdep index'):
                r.driver_order(folder)


if __name__ == '__main__':
    unittest.main()
