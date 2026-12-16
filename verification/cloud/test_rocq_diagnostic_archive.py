"""Safe disposable codec tests plus integrity tests against the pinned v4 tar."""
from dataclasses import replace
import gzip
import io
import lzma
import os
from pathlib import Path
import struct
import tarfile
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import rocq_diagnostic_archive as a

HERE = Path(__file__).resolve().parent
BASE = Path(os.environ.get('ROCQ_ARCHIVE_BASE', HERE / 'evidence/agua-pending-erec-suffix-v4/build.tar.gz'))


def directory():
    return a.Entry(0o700, 101, None)


def data(raw):
    return a.Entry(0o440, 9876543210, raw)


def tar(items):
    buf = io.BytesIO()
    with tarfile.open(mode='w',fileobj=buf) as out:
        for path, kind in items:
            member=tarfile.TarInfo(path)
            member.type=kind
            out.addfile(member)
    return gzip.compress(buf.getvalue())


class Archive(unittest.TestCase):
    def setUp(self):
        tmp=TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.folder=Path(tmp.name)
        self.base={'':directory(),'same':data(b'untouched'),
                   'mix':data((b'long enough line\n'*84)+b'old\n')}
        self.tree={'':directory(),'same':replace(self.base['same'],mode=0o600),
                   'mix':data(b'new\n'+self.base['mix'].data+b'more\n'),
                   'empty': directory(), 'sub':directory(),'sub/new':data(bytes(range(256))),
                   'sub/empty':data(b''), 'sub/evil.py':data(b'raise RuntimeError("never import")')}
        self.raw=a.pack_bytes(self.base,a.V4,'retry',self.tree)

    def edit(self,change):
        plain=lzma.decompress(self.raw[len(a.MAGIC):])
        n=struct.unpack('>I',plain[:4])[0]
        doc=a.parse(plain[4:4+n])
        change(doc)
        new=a.encode(doc)
        return a.MAGIC+lzma.compress(struct.pack('>I',len(new))+new+plain[4+n:])

    def reject(self,fn):
        with self.assertRaises(ValueError):
            a.decode(self.base,a.V4,self.edit(fn))

    def test_roundtrip_modes_times_empty_files_and_binary(self):
        with patch('subprocess.Popen',side_effect=AssertionError):
            root,tree=a.decode(self.base,a.V4,self.raw)
            self.assertEqual((root,tree),('retry',self.tree))
            self.assertEqual(self.raw,a.pack_bytes(self.base,a.V4,root,tree))
            a.reconstruct(self.folder,root,tree)
            self.assertEqual(a.scan(self.folder/root)[0],tree)
            self.assertEqual((self.folder/root/'sub/empty').stat().st_size,0)
            self.assertTrue((self.folder/root/'empty').is_dir())

    def test_existing_restore_root_or_output_cannot_be_reused(self):
        a.reconstruct(self.folder,'retry',self.tree)
        with self.assertRaises(FileExistsError):
            a.reconstruct(self.folder,'retry',self.tree)
        with a.directory(self.folder) as fd:
            a.create_file(fd,'archive',self.raw)
            with self.assertRaises(FileExistsError):
                a.create_file(fd,'archive',b'wrong')
        self.assertEqual((self.folder/'archive').read_bytes(),self.raw)
        with self.assertRaisesRegex(ValueError,'inside input'):
            a.pack(self.base,a.V4,self.folder,self.folder/'inside')

    def test_reject_traversal_absolute_noncanonical_windows_and_duplicate(self):
        for name in ('../escape','/escape','a//file','a/./file','a/../file','C:/x','a\\x','x\0',
                     'same','sub/empty/child','no-parent/child','x.vo'):
            with self.subTest(name=name):
                self.reject(lambda doc:doc['entries'].append([name,384,0,0,a.digest(b''),[]]))
        for name in ('','.', '..','../escape','/tmp/x','sub/name'):
            self.reject(lambda doc:doc.update(root=name))
        with self.assertRaisesRegex(ValueError,'duplicate JSON'):
            a.parse(b'{"name":0,"name":1}')

    def test_invalid_copy_ranges_lengths_and_modes(self):
        def alter(doc,key,value):
            row=next(r for r in doc['entries'] if r[0]=='mix')
            row[key]=value
        for key,val in ((1,-1),(1,0o4755),(1,True),(2,2**63),(3,1<<31),(4,'0'*64),
                        (5,[[-1,50]]),(5,[[0,1<<20]]),(5,[0]),(5,[-1]),(5,[True]),
                        (5,[999999]),(5,None)):
            with self.subTest(key=key,val=val):
                self.reject(lambda doc:alter(doc,key,val))
        self.reject(lambda doc:doc.update(proof_acceptance=True))

    def test_wrong_base_damaged_blob_trailing_data_and_budget(self):
        with self.assertRaisesRegex(ValueError,'wrong base'):
            a.decode(self.base,'0'*64,self.raw)
        with self.assertRaisesRegex(ValueError,'hash mismatch'):
            a.decode({**self.base,'same':data(b'bad')},a.V4,self.raw)
        for bad in (b'',self.raw[:-4],self.raw+b'junk',self.raw+self.raw,
                    self.raw[:42]+b'xyz'+self.raw[45:]):
            with self.assertRaises((ValueError,lzma.LZMAError)):
                a.decode(self.base,a.V4,bad)
        with patch.object(a,'MAX_BYTES',100):
            with self.assertRaises(ValueError):
                a.decode(self.base,a.V4,self.raw)

    def test_tar_validation(self):
        safe=[('root',tarfile.DIRTYPE),('root/file',tarfile.REGTYPE)]
        valid=tar(safe)
        self.assertEqual(len(a.read_base(valid)[1]),2)
        for item in (('root/file',tarfile.REGTYPE),('other',tarfile.DIRTYPE),('root/../x',tarfile.REGTYPE),
                     ('root/x',tarfile.SYMTYPE),('root/x',tarfile.LNKTYPE),('root/x',tarfile.FIFOTYPE),
                     ('/absolute',tarfile.DIRTYPE),('root/x.vo',tarfile.REGTYPE)):
            with self.subTest(item=item), self.assertRaises(ValueError):
                a.read_base(tar(safe+[item]))
        with self.assertRaises(ValueError):
            a.read_base(valid+valid)

    def test_no_symlinks_hardlinks_or_pipes(self):
        src=self.folder/'src'
        src.mkdir()
        (src/'ref').write_bytes(b'data')
        for name in ('pointer','pointer.vo'):
            q=src/name
            q.symlink_to('ref')
            with self.assertRaisesRegex(ValueError,'unsafe member'):
                a.scan(src)
            with self.assertRaises(OSError):
                a.read_path(q,a.digest(b'data'))
            q.unlink()
        alias=self.folder/'alias'
        alias.symlink_to(src)
        with self.assertRaises(OSError):
            a.reconstruct(alias,'tree',self.tree)
        with self.assertRaises(OSError):
            a.scan(alias)
        q=src/'link'
        q.hardlink_to(src/'ref')
        with self.assertRaisesRegex(ValueError,'unsafe member'):
            a.scan(src)
        q.unlink()
        os.mkfifo(q)
        with self.assertRaisesRegex(ValueError,'unsafe member'):
            a.scan(src)

    def test_input_changes_and_bad_hash(self):
        src=self.folder/'source'
        src.write_bytes(b'init')
        stat=src.stat()
        src.write_bytes(b'longer contents')
        with a.directory(self.folder) as fd, self.assertRaisesRegex(ValueError,'replaced'):
            a.read_at(fd,'source',stat)
        with self.assertRaisesRegex(ValueError,'archive hash mismatch'):
            a.read_path(src,a.digest(b'init'))
        with patch.object(a,'validate',return_value={}), patch.object(a,'scan',side_effect=[
                (self.tree,{}),(self.tree,{'X.vo':'0'*64})]):
            with self.assertRaisesRegex(ValueError,'changed during packing'):
                a.pack(self.base,a.V4,self.folder/'source-build',self.folder/'output')
        self.assertFalse((self.folder/'output').exists())

    def test_exclusion_is_limited_to_regular_vo(self):
        (self.folder/'a.vo').write_bytes(b'object')
        (self.folder/'a.vos').write_bytes(b'not an object')
        (self.folder/'nested.vo').mkdir()
        (self.folder/'nested.vo'/'.cache').write_bytes(b'cache')
        tree,objects=a.scan(self.folder,True)
        self.assertEqual(objects,{'a.vo':a.digest(b'object')})
        self.assertEqual(set(tree),{'','a.vos','nested.vo','nested.vo/.cache'})


@unittest.skipUnless(BASE.is_file(),'set ROCQ_ARCHIVE_BASE to the verified full v4 tar')
class Validation(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.name,cls.tree=a.read_base(a.read_path(BASE,a.V4))
        cls.report=a.validate(cls.name,cls.tree)

    def test_base_accounting_and_object_mismatch(self):
        self.assertEqual((self.report['files'],self.report['directories']),(4312,16))
        self.assertEqual(self.report['resource_stop'],'AguaLELFMainSetup')
        with self.assertRaisesRegex(ValueError,'compiler object'):
            a.validate(self.name,self.tree,{})

    def test_reject_missing_and_tampered_build_parts(self):
        for tail in ('/command.log','/samples.jsonl','/receipt.json','/admission.json',
                     'source-pins.json','source-plan.json','identity.json','result.json',
                     'AguaLELFMainSetup.v','compiled/X64Words.json','controls/linux_job.py'):
            path=next(k for k in self.tree if k.endswith(tail))
            with self.subTest(path=path):
                tree=self.tree.copy()
                del tree[path]
                with self.assertRaises((KeyError,ValueError)):
                    a.validate(self.name,tree)
                tree[path]=data(b'{}')
                with self.assertRaises((KeyError,ValueError)):
                    a.validate(self.name,tree)

    def test_reject_unlisted_marker_receipt_bad_flags_or_extra_members(self):
        for path in ('compiled/Fake.json','evidence/unused/receipt.json'):
            with self.assertRaises(ValueError):
                a.validate(self.name,{**self.tree,path:data(b'{}')})
        for field, value in [('compile_only',False),('proof_acceptance',True),('full_port_complete',True),
                             ('recursive_kernel_checked',True),('reused_modules',[]),('commands',[])]:
            result=a.parse(self.tree['result.json'].data)
            result[field]=value
            with self.assertRaises(ValueError):
                a.validate(self.name,{**self.tree,'result.json':data(a.encode(result))})

    def test_origin_identity_object_and_marker_pins(self):
        marker=a.parse(self.tree['compiled/X64Words.json'].data)
        path=marker['origin_marker']['path']
        origin=path.rpartition('/compiled/')[0]
        for pin in (path,origin+'/identity.json',origin+'/X64Words.vo',
                    marker['original_compile_receipt']['receipt']):
            with self.subTest(pin=pin):
                result=a.parse(self.tree['result.json'].data)
                result['origin_metadata_and_artifact_hashes'][pin]='a'*64
                with self.assertRaisesRegex(ValueError,'origin'):
                    a.validate(self.name,{**self.tree,'result.json':data(a.encode(result))})


if __name__=='__main__':
    unittest.main()
