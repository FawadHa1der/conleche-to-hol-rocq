"""Independent CLI source review; models and guarded exclusively owned /tmp only."""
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
AUTHOR=HERE.parent/'hol-stage2-artifact-observer-cli-source-v1'
SOURCE=C/'hol_stage2_artifact_observer_cli_v1.py'
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()=='59f45d85893f1a9ab38194224b92a840b089b331eefcd231954a16df6eeaeb8c'
TREE=ast.parse(SOURCE.read_text())
N={'hashlib':hashlib,'json':json,'math':math,'os':os,'PurePosixPath':PurePosixPath,'re':re,'stat':stat}
exec(compile(ast.Module(body=[n for n in TREE.body if isinstance(n,(ast.FunctionDef,ast.ClassDef,ast.Assign))],type_ignores=[]),'<independent-cli-source>','exec'),N)
PRIOR=runpy.run_path(str(HERE.parent/'hol-stage2-artifact-observer-independent-source-v2/test_independent_v2.py'))
Guard,NoIO=PRIOR['Guard'],PRIOR['NoIO']
FakeFS=PRIOR['M']['FakeFS']
CAT='/sample/catalog.json';SRC='/sample/source.py';PY='/sample/python'


def encode(files,roots=None):return N['canonical_json']({'schema':'hol_stage2_artifact_observation_catalog_v1','scope':N['SCOPE'],'files':sorted(files),'roots':['/sample']if roots is None else roots})
def fixture():
    fs=FakeFS();fs.file(SRC,b'fictional reviewed source');fs.file(PY,b'fictional executable')
    raw=encode([CAT,SRC,PY,'/sample/a']);fs.file(CAT,raw);return fs,raw
def run(fs):return N['_cli_with_ops']([SRC,'--catalog',CAT],PY,fs)


class ContractReview(unittest.TestCase):
    def test_exact_conserved_core_and_three_added_functions(self):
        old=ast.parse((C/'hol_stage2_artifact_observer_v2.py').read_text())
        defs=lambda t:{n.name:ast.dump(n,include_attributes=False)for n in t.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
        a,b=defs(old),defs(TREE)
        self.assertEqual([k for k in a if a[k]!=b[k]],['activate'])
        self.assertEqual(set(b)-set(a),{'_catalog_ingress','_observe_catalog_with_ops','_cli_with_ops'})
        self.assertEqual([ast.dump(n)for n in old.body if isinstance(n,ast.Assign)],[ast.dump(n)for n in TREE.body if isinstance(n,ast.Assign)])
        imports=lambda t:{ast.dump(n)for n in t.body if isinstance(n,(ast.Import,ast.ImportFrom))}
        self.assertEqual(imports(TREE)-imports(old),{"Import(names=[alias(name='sys')])"});self.assertFalse(imports(old)-imports(TREE))
    def test_templates_match_unchanged_binder_and_runner_contract(self):
        command=json.loads((AUTHOR/'ordinary-command-template-v1.json').read_text());review=json.loads((AUTHOR/'reader-review-template-v1.json').read_text())
        self.assertEqual(command['command'],[None,'-I','-B',None,'--catalog',None]);self.assertEqual(command['seconds'],30);self.assertEqual(command['outputs'],[])
        self.assertEqual(command['rss_cap_bytes'],2**30);self.assertEqual(command['reserve_bytes'],7*2**30)
        self.assertEqual(command['lock'],'/workspace/.proof-linux/proof.lock')
        self.assertEqual(command['runner_sha256'],hashlib.sha256((C/'linux_job.py').read_bytes()).hexdigest())
        self.assertEqual(set(review),{'schema','reader_source_member','reader_source_sha256','reader_command','required_observations','source_review_passed','execution_authorized','proof_acceptance','full_port_complete'})
        self.assertEqual(review['reader_source_sha256'],hashlib.sha256(SOURCE.read_bytes()).hexdigest())
        for key in('source_review_passed','execution_authorized','proof_acceptance','full_port_complete'):self.assertIs(review[key],False)
        self.assertIsNone(review['reader_source_member']);self.assertIsNone(review['reader_command'])
        self.assertEqual(hashlib.sha256((C/'hol_stage2_linux_binding_v1.py').read_bytes()).hexdigest(),'cbc7ef95bd771b174517d5e3567f16745d09ffbfc9711991dc2d4bf95a1c5131')
    def test_bad_command_shape_and_all_paths_refuse_before_io(self):
        invalid=(None,True,'--catalog',[],[SRC,'--catalog',CAT,False],[SRC,False,CAT],[SRC,'--catalog',None])
        for argv in invalid:
            with self.subTest(argv=argv):
                ops=NoIO()
                with self.assertRaises(ValueError):N['_cli_with_ops'](argv,PY,ops)
                self.assertFalse(ops.calls)
        for values in((CAT,CAT,PY),(CAT,SRC,CAT),(CAT,SRC,SRC),(CAT,'//sys/fake',PY),(CAT,SRC,'relative'),('/proc/catalog',SRC,PY)):
            with self.subTest(values=values):
                ops=NoIO()
                with self.assertRaises(ValueError):N['_observe_catalog_with_ops'](*values,ops)
                self.assertFalse(ops.calls)


class IngressReview(unittest.TestCase):
    def test_missing_selected_inputs_and_invalid_catalog_stop_before_observer(self):
        valid=fixture()[1];inputs=[b'{"schema":0,"schema":1}',b'NaN',b'1e999',b'null']
        for p in(CAT,SRC,PY):inputs.append(encode([q for q in(CAT,SRC,PY)if q!=p]))
        original=N['_observe_with_ops'];calls=[]
        N['_observe_with_ops']=lambda *args:calls.append(args)
        try:
            for raw in inputs:
                fs,_=fixture();fs.nodes[CAT]['data']=raw
                with self.subTest(raw=raw[:32]),self.assertRaises(ValueError):run(fs)
                self.assertFalse(fs.fds)
                self.assertFalse(any(op=='listdir'for op,*args in fs.audit))
            self.assertFalse(calls)
        finally:N['_observe_with_ops']=original
    def test_exact_cap_catalog_and_growth_detection(self):
        fs,raw=fixture();limit=len(raw)+8;fs.nodes[CAT]['data']=raw+b' '*8
        old=N['MAX_CATALOG_BYTES'];N['MAX_CATALOG_BYTES']=limit
        try:
            captured,paths=N['_catalog_ingress'](CAT,fs)
            self.assertEqual(captured,raw+b' '*8);self.assertIn(CAT,paths);self.assertFalse(fs.fds)
            fs,raw=fixture();fs.nodes[CAT]['data']=raw+b' '*8
            def grow(fs,op,*args):
                if op=='read':fs.hook=None;fs.nodes[CAT]['data']+=b' '
            fs.hook=grow
            with self.assertRaisesRegex(ValueError,'exceed'):N['_catalog_ingress'](CAT,fs)
            self.assertFalse(fs.fds)
            self.assertTrue(all(args[1]<=limit+1 for op,*args in fs.audit if op=='read'))
        finally:N['MAX_CATALOG_BYTES']=old
    def test_nonbytes_and_oversized_read_blocks_close_fd(self):
        for value in(bytearray(b'x'),memoryview(b'x'),None,b'x'*1025):
            fs,_=fixture();fs.read=lambda fd,size:value
            old=N['CHUNK_BYTES'];N['CHUNK_BYTES']=1024
            try:
                with self.subTest(kind=type(value).__name__),self.assertRaises(ValueError):run(fs)
                self.assertFalse(fs.fds)
            finally:N['CHUNK_BYTES']=old
    def test_whole_two_pass_observer_called_once_with_ingress_bytes(self):
        fs,raw=fixture();old=N['_observe_with_ops'];calls=[]
        def observe(actual,ops):calls.append((actual,ops));return old(actual,ops)
        N['_observe_with_ops']=observe
        try:
            emitted=run(fs);document=N['strict_json'](emitted)
            self.assertEqual(calls,[(raw,fs)]);self.assertEqual(document['before'],document['after'])
            self.assertEqual(emitted,N['canonical_json'](document));self.assertFalse(fs.fds)
        finally:N['_observe_with_ops']=old
    def test_both_catalog_hash_joins_and_every_initial_identity_are_checked(self):
        original=N['_observe_with_ops']
        for label in('before','after'):
            for field in('hash','catalog_inode','ancestor_inode','missing_ancestor'):
                fs,_=fixture()
                def wrong(raw,ops):
                    document=original(raw,ops)
                    if field=='hash':document[label]['files'][CAT]='0'*64
                    elif field=='catalog_inode':document[label]['paths'][CAT]['ino']+=1
                    elif field=='ancestor_inode':document[label]['paths']['/sample']['ino']+=1
                    else:document[label]['paths'].pop('/')
                    return document
                N['_observe_with_ops']=wrong
                try:
                    with self.subTest(label=label,field=field),self.assertRaisesRegex(ValueError,'catalog bytes|ingress identities'):run(fs)
                    self.assertFalse(fs.fds)
                finally:N['_observe_with_ops']=original
    def test_source_and_interpreter_aliases_require_lexical_selected_paths(self):
        fs,raw=fixture();fs.symlink('/sample/source-alias.py','source.py');fs.symlink('/sample/python-alias','python')
        selected=[CAT,SRC,PY,'/sample/source-alias.py','/sample/python-alias']
        fs.nodes[CAT]['data']=encode(selected)
        emitted=N['_cli_with_ops'](['/sample/source-alias.py','--catalog',CAT],'/sample/python-alias',fs)
        doc=N['strict_json'](emitted)
        self.assertEqual(doc['before']['paths']['/sample/python-alias']['canonical_path'],PY)
        self.assertEqual(doc['before']['files']['/sample/source-alias.py'],doc['before']['files'][SRC])
        self.assertFalse(fs.fds)


class ActivationReview(unittest.TestCase):
    def setUp(self):
        self.previous_sys=N.get('sys');self.previous_os=N['_OS'];self.fs,_=fixture();self.output=io.BytesIO()
        self.fake=SimpleNamespace(argv=[SRC,'--catalog',CAT],executable=PY,flags=SimpleNamespace(isolated=1,dont_write_bytecode=1,ignore_environment=1,no_user_site=1),stdout=SimpleNamespace(buffer=self.output))
        N['sys']=self.fake;N['_OS']=lambda:self.fs
    def tearDown(self):
        N['_OS']=self.previous_os
        if self.previous_sys is None:N.pop('sys',None)
        else:N['sys']=self.previous_sys
    def test_flag_refusal_precedes_observation_and_stdout(self):
        for name in('isolated','dont_write_bytecode','ignore_environment','no_user_site'):
            setattr(self.fake.flags,name,0)
            with self.subTest(name=name),self.assertRaisesRegex(ValueError,'isolated'):N['activate']()
            setattr(self.fake.flags,name,1)
        self.assertFalse(self.fs.audit);self.assertEqual(self.output.getvalue(),b'')
    def test_complete_observer_failure_emits_no_bytes(self):
        old=N['_observe_with_ops']
        def fail(*args):raise ValueError('independent simulated full observer failure')
        N['_observe_with_ops']=fail
        try:
            with self.assertRaisesRegex(ValueError,'full observer'):N['activate']()
            self.assertEqual(self.output.getvalue(),b'');self.assertFalse(self.fs.fds)
        finally:N['_observe_with_ops']=old
    def test_write_boolean_short_and_oversized_counts_refuse_without_flush(self):
        for mode in('bool','short','long'):
            class Writer:
                def __init__(self):self.calls=[]
                def write(self,raw):self.calls.append(raw);return True if mode=='bool'else len(raw)+(-1 if mode=='short'else 1)
                def flush(self):raise AssertionError('invalid write count reached flush')
            writer=Writer();self.fake.stdout.buffer=writer
            with self.subTest(mode=mode),self.assertRaisesRegex(ValueError,'incomplete canonical stdout'):N['activate']()
            self.assertEqual(len(writer.calls),1);self.assertFalse(self.fs.fds)
    def test_write_and_flush_errors_propagate(self):
        for mode in('write','flush'):
            class Writer:
                def __init__(self):self.written=[]
                def write(self,raw):
                    if mode=='write':raise OSError('independent write failure')
                    self.written.append(raw);return len(raw)
                def flush(self):raise OSError('independent flush failure')
            writer=Writer();self.fake.stdout.buffer=writer
            with self.subTest(mode=mode),self.assertRaises(OSError):N['activate']()
            self.assertEqual(len(writer.written),int(mode=='flush'));self.assertFalse(self.fs.fds)


class OwnedIngressReview(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory(prefix='independent-catalog-cli-',dir='/tmp')
        self.base=Path(self.temp.name);self.root=str(self.base);self.cat=str(self.base/'catalog.json');self.src=str(self.base/'source.py');self.py=str(self.base/'python')
        Path(self.src).write_bytes(b'owned fictional source');Path(self.py).write_bytes(b'owned fictional interpreter')
        self.raw=encode([self.cat,self.src,self.py],[self.root]);Path(self.cat).write_bytes(self.raw);self.ops=Guard(self.root)
    def tearDown(self):
        self.ops.before=None;self.ops.close_fault=None
        for fd in list(self.ops.fds):self.ops.close(fd)
        self.temp.cleanup()
    def invoke(self):return N['_cli_with_ops']([self.src,'--catalog',self.cat],self.py,self.ops)
    def test_real_bounded_ingress_and_frozen_pure_binder_shape(self):
        raw=self.invoke();doc=N['strict_json'](raw)
        self.assertEqual(raw,N['canonical_json'](doc));self.assertEqual(doc['before'],doc['after'])
        self.assertEqual(doc['before']['files'][self.cat],hashlib.sha256(self.raw).hexdigest())
        import sys
        sys.path.insert(0,str(C));import hol_stage2_linux_binding_v1 as binder
        artifacts={str(i):{'path':p,'sha256':h}for i,(p,h)in enumerate(doc['before']['files'].items())}
        self.assertEqual(binder.validate_observations(doc,artifacts),doc['before']);self.assertFalse(self.ops.fds)
    def test_catalog_leaf_swap_before_open_refuses_without_bytes(self):
        def replace(operation,path,fd):
            if operation=='open'and path==self.cat:
                self.ops.before=None;Path(self.cat).rename(self.base/'original.json');Path(self.cat).symlink_to('original.json')
        self.ops.before=replace
        with self.assertRaises((ValueError,OSError)):self.invoke()
        self.assertFalse(any(op=='read'for op,path in self.ops.calls));self.assertFalse(self.ops.fds)
    def test_catalog_open_child_cleanup_after_parent_close_error(self):
        self.ops.close_fault=lambda path,others:path==self.root and self.cat in others
        with self.assertRaises(OSError):self.invoke()
        self.assertFalse(self.ops.fds);self.assertFalse(any(op=='read'for op,path in self.ops.calls))
    def test_catalog_same_bytes_replaced_after_ingress_refuses_identity_join(self):
        old=N['_observe_with_ops']
        def replaced(raw,ops):
            Path(self.cat).rename(self.base/'old-catalog.json');Path(self.cat).write_bytes(self.raw)
            return old(raw,ops)
        N['_observe_with_ops']=replaced
        try:
            with self.assertRaisesRegex(ValueError,'ingress identities'):self.invoke()
            self.assertFalse(self.ops.fds)
        finally:N['_observe_with_ops']=old


if __name__=='__main__':unittest.main()
