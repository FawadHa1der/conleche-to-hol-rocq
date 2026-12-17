"""Generations 3 and 4. No proof jobs or live proof directories."""
from contextlib import ExitStack
import gzip
import io
import os
from pathlib import Path
import tarfile
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import rocq_staged_sources as s
from rocq_diagnostic_archive import digest, encode, parse, need
from test_rocq_staged_sources import checked_tree


def tar_bytes(name,tree):
    data = io.BytesIO()
    with tarfile.open(fileobj=data,mode='w') as tar:
        for path,item in sorted(tree.items()):
            entry = tarfile.TarInfo(name+('/'+path if path else ''))
            entry.mode = item.mode
            entry.mtime = item.mtime//10**9
            if item.data is None:
                entry.type = tarfile.DIRTYPE
                tar.addfile(entry)
            else:
                entry.size = len(item.data)
                tar.addfile(entry,io.BytesIO(item.data))
    return gzip.compress(data.getvalue())


class Review(unittest.TestCase):
    def test_immutable_rosters(self):
        def read(path,pin):
            file = Path(s.copies.origins.ROOT)/path
            if path.name == 'manifest.json' and not file.exists():
                file = Path(s.__file__).with_name('manifest-'+path.parent.name.rsplit('-',1)[1]+'.json')
            raw = file.read_bytes()
            need(digest(raw) == pin,'different publication: '+str(path))
            return raw
        with patch.object(s,'committed',read):
            seen = set()
            for generation,n,count,size in [(3,32,105861,1330310154),(4,21,36645,630200807)]:
                _,pins,specs = s.recent(generation)
                self.assertEqual(len(pins),n)
                self.assertTrue(seen.isdisjoint(pins))
                self.assertTrue(set(pins).isdisjoint(s.PROTECTED | s.OTHER_PROTECTED))
                self.assertEqual(sum(t['count'] for t in specs.values()),count)
                self.assertEqual(sum(t['bytes'] for t in specs.values()),size)
                seen.update(pins)
        self.assertEqual(len(seen),53)


class NewTrials(unittest.TestCase):
    def setUp(self):
        stack = ExitStack()
        self.addCleanup(stack.close)
        self.base = Path(stack.enter_context(TemporaryDirectory())).resolve()
        self.lock = self.base/'lock'
        self.lock.touch()
        self.docs = {}
        self.pins = {}
        stack.enter_context(patch.multiple(s,BASE=self.base,DEFAULT_LOCK=self.lock,
             NEW_MANIFESTS=self.pins,OLDER={},committed=self.committed))
        raw = tar_bytes('base',{'':s.retry.Entry(0o700,0,None)})
        stack.enter_context(patch.object(s.retry,'V4',self.publish(s.BASE_ARCHIVE,raw)))
        base = s.retry.read_base(raw)[1]
        self.manifests,self.plan,self.sha,self.before = {},{},{},{}
        self.names = {3:['source-trial-v1','source-trial-v2'],4:['source-tar-v1','source-tar-v2']}
        for i,names in self.names.items():
            prior = f'earlier-v{i}/index.json.gz'
            times,rows = {},{}
            for name in names:
                folder = self.base/name
                tree = self.before[name] = checked_tree(folder)
                s.retry.reconstruct(self.base,name,tree)
                stamp = tree[''].mtime
                for f in ('Reuse.vo','Fresh.vo'):
                    (folder/f).write_bytes(f.encode())
                os.utime(folder,ns=(stamp,stamp))
                row = rows[name] = dict(count=2,failed=True,object_index=prior,
                    bytes=sum(len(tree[f].data) for f in ('Reuse.v','Another.v')))
                prefix = s.EVIDENCE/name
                if i == 3:
                    raw = s.retry.pack_bytes(base,s.retry.V4,name,tree)
                    row['archive'] = self.publish(prefix/'build.retry.xz',raw)
                    doc = dict(s.retry.validate(name,tree),archive_sha256=digest(raw),base_sha256=s.retry.V4)
                    row['publication'] = self.publish(prefix/'archive.json',encode(doc))
                else:
                    raw = tar_bytes(name,tree)
                    row['archive'] = self.publish(prefix/'build.tar.gz',raw)
                    row['publication'] = self.publish(prefix/'build.tar.gz.sha256',
                                                      (digest(raw)+'  archive\n').encode())
                    old = s.retry.read_base(raw)[1]
                    times[name] = row['times'] = s.copies.history_times(old,tree,'check')
            raw = gzip.compress(encode(dict(times=times,copies=dict.fromkeys(names,{}))))
            self.manifests[i] = dict(schema=i,trials=rows,prior={prior:self.publish(s.EVIDENCE/prior,raw)},
                                     **s.FLAGS)
            self.republish(i)
            self.plan[i] = s.execute('plan',generation=i)
            self.sha[i] = self.publish(self.path(i)/'plan.json',encode(self.plan[i])+b'\n')

    def path(self,generation):
        return s.EVIDENCE/f'rocq-staged-sources-v{generation}'

    def republish(self,i):
        self.pins[i] = self.publish(self.path(i)/'manifest.json',encode(self.manifests[i]))

    def publish(self,path,data):
        self.docs[path] = data
        return digest(data)

    def committed(self,path,pin):
        raw = self.docs[path]
        need(digest(raw) == pin,'uncommitted')
        return raw

    def update(self,i,action='retire',only=None):
        return s.execute(action,self.sha[i],True,only,generation=i)

    def test_compact_and_tar_roundtrip_with_partial_objects(self):
        for i in (3,4):
            a,b = self.names[i]
            self.assertEqual(self.plan[i]['schema'],i)
            dry = s.execute('retire',self.sha[i],generation=i)
            self.assertFalse(dry['applied'] or dry['proof_acceptance'] or dry['full_port_complete'])
            self.assertEqual(dry['changes'],{a:2,b:2})
            self.assertTrue((self.base/a/'Reuse.v').exists())
            self.assertEqual(self.update(i)['changes'],dry['changes'])
            self.assertFalse((self.base/a/'Reuse.v').exists())
            self.assertEqual(self.update(i)['bytes'],0)
            for name in (a,b):
                for leaf in ('Fresh.v','Failure.v','Blocked.v','Reuse.vo','Fresh.vo','identity.json'):
                    self.assertTrue((self.base/name/leaf).exists())
            self.update(i,'restore',a)
            self.assertEqual(s.retry.scan(self.base/a)[0],self.before[a])
            self.assertFalse((self.base/b/'Reuse.v').exists())
            self.update(i,'restore')
            self.assertEqual(s.retry.scan(self.base/b)[0],self.before[b])
            self.assertEqual(self.plan[i],s.execute('plan',generation=i))

    def test_tar_time_binds_all_files(self):
        a,b = self.names[4]
        for leaf in ('Reuse.v','Fresh.v','compiled/Reuse.json'):
            path = self.base/b/leaf
            stamp = path.stat().st_mtime_ns
            os.utime(path,ns=(stamp+1,stamp+1))
            with self.assertRaisesRegex(ValueError,'historical times'):
                self.update(4)
            self.assertTrue((self.base/a/'Reuse.v').exists())
            os.utime(path,ns=(stamp,stamp))

    def test_interrupted_unlink_exact_nanoseconds(self):
        a,b = self.names[4]
        (self.base/a/'Reuse.v').unlink()
        self.assertEqual(self.update(4,'restore',a)['changes'],{a:1})
        self.assertEqual(s.retry.scan(self.base/a)[0],self.before[a])
        self.assertEqual(self.plan[4],s.execute('plan',generation=4))
        self.assertIn('source_times',self.plan[4]['trials'][b])

    def test_tar_wrong_timestamp_even_when_repinned(self):
        a,b = self.names[4]
        self.update(4)
        row = self.plan[4]['trials'][b]
        row['source_times']['Reuse.v'] += 1
        self.sha[4] = self.publish(self.path(4)/'plan.json',encode(self.plan[4])+b'\n')
        with self.assertRaisesRegex(ValueError,'historical times'):
            self.update(4,'restore')
        self.assertFalse((self.base/a/'Reuse.v').exists())

    def test_generation_isolation(self):
        for i in (3,4):
            with self.assertRaisesRegex(ValueError,'unreviewed'):
                self.update(i,only=self.names[7-i][0])
            for n in (*s.PROTECTED,*s.OTHER_PROTECTED):
                with self.assertRaisesRegex(ValueError,'unreviewed'):
                    self.update(i,only=n)
            with self.assertRaisesRegex(ValueError,'uncommitted'):
                s.execute('retire',self.sha[7-i],True,generation=i)
            with patch.object(s,'PROTECTED',{self.names[i][0]}),self.assertRaisesRegex(ValueError,'protected'):
                self.update(i)

    def test_archive_and_publication_tamper(self):
        for i in (3,4):
            a,b = self.names[i]
            path = s.EVIDENCE/b
            label = 'build.retry.xz' if i==3 else 'build.tar.gz'
            sidecar = 'archive.json' if i==3 else 'build.tar.gz.sha256'
            for item in (path/label,path/sidecar,self.path(i)/'manifest.json',
                         s.EVIDENCE/next(iter(self.manifests[i]['prior']))):
                old = self.docs[item]
                self.docs[item] += b'changed'
                with self.assertRaisesRegex(ValueError,'uncommitted'):
                    self.update(i)
                self.docs[item] = old
                self.assertTrue((self.base/a/'Reuse.v').exists())

    def test_old_generation_overlap(self):
        old = s.EVIDENCE/'old.json'
        key = self.publish(old,encode(dict(trials={self.names[3][0]:{}})))
        with patch.object(s,'OLDER',{old:key}),self.assertRaisesRegex(ValueError,'protected'):
            self.update(3)


if __name__ == '__main__':
    unittest.main()
