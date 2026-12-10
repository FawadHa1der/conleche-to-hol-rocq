"""Source/fixture-only CLI checks; no real project or toolchain observation."""
import ast
import copy
import hashlib
import io
import json
import math
import os
from pathlib import Path,PurePosixPath
import re
import runpy
import stat
import tempfile
from types import SimpleNamespace
import unittest

HERE=Path(__file__).resolve().parent
C=HERE.parents[1]
V2=HERE.parent/'hol-stage2-artifact-observer-source-v2'
SOURCE=C/'hol_stage2_artifact_observer_cli_v1.py'
TREE=ast.parse(SOURCE.read_text())
N={'hashlib':hashlib,'json':json,'math':math,'os':os,'PurePosixPath':PurePosixPath,'re':re,'stat':stat}
exec(compile(ast.Module(body=[n for n in TREE.body if isinstance(n,(ast.FunctionDef,ast.ClassDef,ast.Assign))],type_ignores=[]),'<fictional-cli-candidate>','exec'),N)
M=runpy.run_path(str(V2/'test_artifact_observer_v2.py'))
FakeFS=M['FakeFS']
SOURCE_PATH='/sample/observer.py'
INTERPRETER='/sample/python'
CATALOG='/sample/catalog.json'


def fixture():
    fs=FakeFS();fs.file(SOURCE_PATH,b'fictional source');fs.file(INTERPRETER,b'fictional executable')
    raw=N['canonical_json']({'schema':'hol_stage2_artifact_observation_catalog_v1','scope':N['SCOPE'],
        'files':sorted([SOURCE_PATH,INTERPRETER,CATALOG,'/sample/a','/sample/link','/sample/sub/b']),'roots':['/sample']})
    fs.file(CATALOG,raw)
    return fs,raw


class CLIIngress(unittest.TestCase):
    def run_cli(self,fs):return N['_cli_with_ops']([SOURCE_PATH,'--catalog',CATALOG],INTERPRETER,fs)

    def test_existing_five_field_canonical_document_and_self_catalog(self):
        fs,raw=fixture();emitted=self.run_cli(fs);document=N['strict_json'](emitted)
        self.assertEqual(emitted,N['canonical_json'](document))
        self.assertEqual(set(document),{'schema','before','after','observer_receipt_member','scope'})
        self.assertEqual(document['before'],document['after'])
        self.assertEqual(document['before']['files'][CATALOG],hashlib.sha256(raw).hexdigest())
        self.assertFalse(fs.fds)

    def test_exact_cli_shape_rejected_before_io(self):
        for argv in([],['x'],[SOURCE_PATH,'--catalog'],[SOURCE_PATH,'--wrong',CATALOG],[SOURCE_PATH,'--catalog',CATALOG,'extra'],(SOURCE_PATH,'--catalog',CATALOG)):
            with self.subTest(argv=argv):
                fs,raw=fixture()
                with self.assertRaises(ValueError):N['_cli_with_ops'](argv,INTERPRETER,fs)
                self.assertFalse(fs.audit)

    def test_bad_paths_and_input_collisions_reject_before_io(self):
        for paths in((CATALOG,SOURCE_PATH,SOURCE_PATH),('//proc/cat',SOURCE_PATH,INTERPRETER),(CATALOG,'relative',INTERPRETER),(CATALOG,SOURCE_PATH,'/sys/fake')):
            with self.subTest(paths=paths):
                fs,raw=fixture()
                with self.assertRaises(ValueError):N['_observe_catalog_with_ops'](*paths,fs)
                self.assertFalse(fs.audit)

    def test_catalog_leaf_and_ancestor_aliases_refuse_before_ingress_bytes(self):
        for mode in('leaf','ancestor'):
            with self.subTest(mode=mode):
                fs,raw=fixture()
                if mode=='leaf':fs.file('/sample/target.json',raw);fs.symlink(CATALOG,'target.json');path=CATALOG
                else:fs.symlink('/alias','/sample');path='/alias/catalog.json'
                with self.assertRaisesRegex(ValueError,'canonical regular'):N['_observe_catalog_with_ops'](path,SOURCE_PATH,INTERPRETER,fs)
                self.assertFalse(any(e[0]=='read'for e in fs.audit));self.assertFalse(fs.fds)

    def test_catalog_hardlink_special_and_directory_refuse_before_bytes(self):
        for mode in('hardlink','fifo','directory'):
            with self.subTest(mode=mode):
                fs,raw=fixture()
                if mode=='hardlink':fs.nodes[CATALOG]['nlink']=2
                else:fs.nodes[CATALOG]['kind']=stat.S_IFIFO if mode=='fifo'else stat.S_IFDIR
                with self.assertRaises(ValueError):self.run_cli(fs)
                self.assertFalse(any(e[0]=='read'for e in fs.audit));self.assertFalse(fs.fds)

    def test_empty_and_oversize_catalog_refuse_before_bytes(self):
        for size in(0,4097):
            fs,raw=fixture();fs.nodes[CATALOG]['data']=b'x'*size
            old=N['MAX_CATALOG_BYTES'];N['MAX_CATALOG_BYTES']=4096
            try:
                with self.subTest(size=size),self.assertRaisesRegex(ValueError,'ingress byte-size'):self.run_cli(fs)
                self.assertFalse(any(e[0]=='read'for e in fs.audit));self.assertFalse(fs.fds)
            finally:N['MAX_CATALOG_BYTES']=old

    def test_malformed_or_omitted_inputs_never_reach_observation(self):
        valid=N['strict_json'](fixture()[1]);bad=[b'{"a":1,"a":2}',b'1e400',b'null']
        for missing in(CATALOG,SOURCE_PATH,INTERPRETER):
            value=copy.deepcopy(valid);value['files'].remove(missing);bad.append(N['canonical_json'](value))
        value=copy.deepcopy(valid);value['files'].reverse();bad.append(N['canonical_json'](value))
        old=N['_observe_with_ops'];called=[]
        def forbidden(*args):called.append(True);raise AssertionError('observation reached before valid ingress')
        N['_observe_with_ops']=forbidden
        try:
            for raw in bad:
                fs,_=fixture();fs.nodes[CATALOG]['data']=raw
                with self.subTest(raw=raw[:40]),self.assertRaises(ValueError):self.run_cli(fs)
                self.assertFalse(fs.fds)
            self.assertEqual(called,[])
        finally:N['_observe_with_ops']=old

    def test_catalog_growth_short_read_and_metadata_change_refuse(self):
        for mode in('growth','short','identity'):
            with self.subTest(mode=mode):
                fs,raw=fixture()
                def change(fs,op,*args):
                    if op=='read':
                        fs.hook=None
                        if mode=='growth':fs.nodes[CATALOG]['data']+=b' '
                        elif mode=='short':fs.nodes[CATALOG]['data']=raw[:-1]
                        else:fs.nodes[CATALOG]['time']+=1
                fs.hook=change
                with self.assertRaises(ValueError):self.run_cli(fs)
                self.assertFalse(fs.fds)

    def test_ingress_read_error_closes_all_descriptors(self):
        fs,raw=fixture()
        def fail(fs,op,*args):
            if op=='read':raise OSError('fictional ingress read fault')
        fs.hook=fail
        with self.assertRaises(OSError):self.run_cli(fs)
        self.assertFalse(fs.fds)

    def test_invalid_stream_block_refuses(self):
        for block in('text',b'x'*1025):
            fs,raw=fixture();fs.read=lambda fd,n:block
            old=N['CHUNK_BYTES'];N['CHUNK_BYTES']=1024
            try:
                with self.subTest(kind=type(block).__name__),self.assertRaises(ValueError):self.run_cli(fs)
                self.assertFalse(fs.fds)
            finally:N['CHUNK_BYTES']=old

    def test_catalog_changed_after_ingress_cannot_select_old_scope(self):
        fs,raw=fixture();old=N['_observe_with_ops']
        def changed(raw,ops):
            fs.nodes[CATALOG]['data']=raw[:-1]+b' '
            return old(raw,ops)
        N['_observe_with_ops']=changed
        try:
            with self.assertRaisesRegex(ValueError,'catalog bytes differ'):self.run_cli(fs)
            self.assertFalse(fs.fds)
        finally:N['_observe_with_ops']=old

    def test_catalog_or_ancestor_replaced_after_ingress_refuses(self):
        for path in(CATALOG,'/sample'):
            fs,raw=fixture();old=N['_observe_with_ops']
            def changed(raw,ops):
                fs.nodes[path]['ino']+=1000
                return old(raw,ops)
            N['_observe_with_ops']=changed
            try:
                with self.subTest(path=path),self.assertRaisesRegex(ValueError,'ingress identities'):self.run_cli(fs)
                self.assertFalse(fs.fds)
            finally:N['_observe_with_ops']=old

    def test_frozen_binder_accepts_exact_supported_document(self):
        import sys
        sys.path.insert(0,str(C));import hol_stage2_linux_binding_v1 as binder
        fs,raw=fixture();document=N['strict_json'](self.run_cli(fs))
        artifacts={str(i):{'path':path,'sha256':pin}for i,(path,pin)in enumerate(document['before']['files'].items())}
        self.assertEqual(binder.validate_observations(document,artifacts),document['before'])

    def test_cleared_v2_algorithm_and_constants_are_conserved(self):
        old=ast.parse((C/'hol_stage2_artifact_observer_v2.py').read_text())
        names=lambda tree:{n.name:ast.dump(n,include_attributes=False)for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
        a,b=names(old),names(TREE)
        self.assertEqual({k for k in a if a[k]!=b[k]},{'activate'})
        self.assertEqual(set(b)-set(a),{'_catalog_ingress','_observe_catalog_with_ops','_cli_with_ops'})
        assignments=lambda tree:[ast.dump(n,include_attributes=False)for n in tree.body if isinstance(n,ast.Assign)]
        self.assertEqual(assignments(old),assignments(TREE))


class ActivationFixture(unittest.TestCase):
    def setUp(self):
        self.old_sys=N.get('sys');self.old_os=N['_OS'];self.fs,_=fixture();self.output=io.BytesIO()
        self.fake=SimpleNamespace(flags=SimpleNamespace(isolated=1,dont_write_bytecode=1,ignore_environment=1,no_user_site=1),
             argv=[SOURCE_PATH,'--catalog',CATALOG],executable=INTERPRETER,stdout=SimpleNamespace(buffer=self.output))
        N['sys']=self.fake;N['_OS']=lambda:self.fs

    def tearDown(self):
        N['_OS']=self.old_os
        if self.old_sys is None:N.pop('sys',None)
        else:N['sys']=self.old_sys

    def test_isolated_mock_entry_writes_exact_document_once(self):
        N['activate']();raw=self.output.getvalue();document=N['strict_json'](raw)
        self.assertEqual(raw,N['canonical_json'](document));self.assertFalse(self.fs.fds)

    def test_nonisolated_flags_refuse_before_io(self):
        for field in('isolated','dont_write_bytecode','ignore_environment','no_user_site'):
            setattr(self.fake.flags,field,0)
            with self.subTest(field=field),self.assertRaisesRegex(ValueError,'isolated'):N['activate']()
            setattr(self.fake.flags,field,1)
        self.assertFalse(self.fs.audit);self.assertEqual(self.output.getvalue(),b'')

    def test_failed_ingress_emits_nothing(self):
        self.fs.nodes[CATALOG]['data']=b'{'
        with self.assertRaises(ValueError):N['activate']()
        self.assertEqual(self.output.getvalue(),b'');self.assertFalse(self.fs.fds)

    def test_short_stdout_write_fails(self):
        class Short:
            def __init__(self):self.calls=[]
            def write(self,raw):self.calls.append(raw);return len(raw)-1
            def flush(self):raise AssertionError('flush after refused partial write')
        short=Short();self.fake.stdout.buffer=short
        with self.assertRaisesRegex(ValueError,'incomplete canonical stdout'):N['activate']()
        self.assertEqual(len(short.calls),1);self.assertFalse(self.fs.fds)


class OwnedCatalogIngress(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory(prefix='hol-observer-cli-fiction-',dir='/tmp')
        self.root=Path(self.tmp.name);self.source=str(self.root/'observer.py');self.interpreter=str(self.root/'python');self.catalog=str(self.root/'catalog.json')
        Path(self.source).write_bytes(b'owned fictional source');Path(self.interpreter).write_bytes(b'owned fictional executable')
        raw=N['canonical_json']({'schema':'hol_stage2_artifact_observation_catalog_v1','scope':N['SCOPE'],
            'files':sorted([self.source,self.interpreter,self.catalog]),'roots':[str(self.root)]})
        Path(self.catalog).write_bytes(raw)
        preserved=runpy.run_path(str(V2/'test_preserved_blocker_regressions_v2.py'))
        self.guard=preserved['OwnedGuard'](str(self.root))

    def tearDown(self):
        for fd in list(self.guard.fds):self.guard.close(fd)
        self.tmp.cleanup()

    def invoke(self):return N['_cli_with_ops']([self.source,'--catalog',self.catalog],self.interpreter,self.guard)

    def test_real_guarded_catalog_ingress_joins_exact_output(self):
        raw=self.invoke();document=N['strict_json'](raw)
        self.assertEqual(document['before'],document['after'])
        self.assertEqual(document['before']['files'][self.catalog],hashlib.sha256(Path(self.catalog).read_bytes()).hexdigest())
        self.assertEqual(raw,N['canonical_json'](document));self.assertFalse(self.guard.fds)
        self.assertTrue(all(p.startswith(str(self.root)+'/')or p==str(self.root)for op,p in self.guard.calls if op in('read','listdir')))

    def test_real_catalog_alias_refuses_without_bytes(self):
        Path(self.catalog).rename(self.root/'original.json');Path(self.catalog).symlink_to('original.json')
        with self.assertRaisesRegex(ValueError,'canonical regular'):self.invoke()
        self.assertFalse(any(op=='read'for op,p in self.guard.calls));self.assertFalse(self.guard.fds)

    def test_real_ingress_metadata_change_is_refused(self):
        def mutate(path):
            self.guard.after_read=None;os.chmod(path,0o400)
        self.guard.after_read=mutate
        with self.assertRaisesRegex(ValueError,'identity changed across ingress'):self.invoke()
        self.assertFalse(self.guard.fds)

    def test_real_ingress_read_exception_closes_descriptors(self):
        def fail(fd,size):raise OSError('owned fixture ingress fault')
        self.guard.read=fail
        with self.assertRaises(OSError):self.invoke()
        self.assertFalse(self.guard.fds)


def inherited_suite():
    suite=unittest.TestSuite();excluded={'test_cli_activation_closed_before_io','test_no_imported_operational_module_or_production_entry_in_fixture','test_cli_remains_unconditional_refusal'}
    for filename in('test_artifact_observer_v2.py','test_artifact_observer_owned_files_v2.py','test_preserved_blocker_regressions_v2.py'):
        loaded=runpy.run_path(str(V2/filename));namespace=loaded['N']
        body=[n for n in TREE.body if isinstance(n,(ast.FunctionDef,ast.Assign))or isinstance(n,ast.ClassDef)and(n.name!='_OS'or '_OS'in namespace)]
        exec(compile(ast.Module(body=body,type_ignores=[]),'<successor-source-in-preserved-fixture>','exec'),namespace)
        for value in loaded.values():
            if isinstance(value,type)and issubclass(value,unittest.TestCase):
                for method in unittest.defaultTestLoader.getTestCaseNames(value):
                    if method not in excluded:suite.addTest(value(method))
    return suite


if __name__=='__main__':unittest.main()
