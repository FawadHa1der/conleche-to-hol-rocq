"""Independent fictional-frame/receipt tests; no actual prefix or proof reads."""
import contextlib
import copy
import hashlib
import inspect
import json
import os
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

C=Path(__file__).resolve().parents[2]
BLOCKED=[]
def deny_actual(event,args):
    if event in ('subprocess.Popen','os.system','os.fork','os.forkpty','os.posix_spawn','os.posix_spawnp'):
        BLOCKED.append([event,str(args)[:100]]);raise AssertionError('no child process')
    if event in ('open','os.scandir','os.listdir') and args and isinstance(args[0],(str,bytes,os.PathLike)):
        p=os.path.abspath(os.fsdecode(args[0]))
        if any(p==r or p.startswith(r+'/')for r in ('/workspace/.proof-native','/proc','/workspace/upstream-con-leche','/workspace/upstream-con-agua')):
            BLOCKED.append([event,p]);raise AssertionError('actual evidence forbidden')
sys.addaudithook(deny_actual)
sys.dont_write_bytecode=True
sys.path.insert(0,str(C))
import test_hol_remaining100_v3 as fixture
import hol_remaining100_toolchain_frame_v1 as frame
import hol_remaining100_snapshot_v2 as snap
import review_hol_remaining100_v3 as audit
import hol_remaining100_contract_v1 as contract

class ExtraFrame(fixture.ToolchainFrameTests):
    def test_alias_bytes_and_canonical_input_collapse(self):
        p,f,i=self.fixture();s=snap.Snapshot();inputs=frame.check_frame(s,f);s.finish()
        self.assertNotIn(str(p/'bin/tool'),inputs)
        self.assertEqual(inputs[str(p/'bin/tool.opt')],f['files']['bin/tool']['sha256'])
        self.assertEqual(set(inputs),{str(p/'bin/tool.opt'),str(p/'lib/findlib.conf'),str(p/'lib/pkg/unit.cmi')})
        self.assertIn(str(p/'bin/tool'),s.paths);self.assertIn(str(p/'bin/tool'),s.files)

    def test_prefix_itself_alias_refused_without_payload_read(self):
        p,f,i=self.fixture();q=self.root/'prefix-alias';q.symlink_to(p,target_is_directory=True)
        f['prefix']=str(q)
        with patch.object(snap.Snapshot,'open_regular',side_effect=AssertionError('unexpected payload')):
            with self.assertRaises(ValueError):frame.check_frame(snap.Snapshot(),f)

    def test_same_bytes_alias_alternative_target_refused(self):
        p,f,i=self.fixture();(p/'bin/other.opt').write_bytes((p/'bin/tool.opt').read_bytes())
        (p/'bin/tool').unlink();(p/'bin/tool').symlink_to('other.opt')
        with patch.object(snap.Snapshot,'open_regular',side_effect=AssertionError('unexpected payload')):
            with self.assertRaises(ValueError):frame.check_frame(snap.Snapshot(),f)

    def test_trailing_slash_or_parent_source_descriptor_rejected(self):
        p,f,i=self.fixture()
        for name in ('lib/findlib.conf/','lib/../lib/findlib.conf','lib//findlib.conf'):
            with self.subTest(name=name):
                b=copy.deepcopy(f);b['files'][name]=b['files'].pop('lib/findlib.conf')
                inv=copy.deepcopy(i);inv['sha256'][name]=inv['sha256'].pop('lib/findlib.conf')
                with self.assertRaises(ValueError):frame.validate_definition(b,inv)

    def test_observed_kind_boolean_cannot_be_regular(self):
        p,f,i=self.fixture();s=snap.Snapshot();original=s.inventory
        def malformed(root):
            tree=original(root)
            if root==p/'lib':tree['findlib.conf']=(True,str(p/'lib/findlib.conf'))
            return tree
        with patch.object(s,'inventory',side_effect=malformed):
            with patch.object(s,'open_regular',side_effect=AssertionError('unexpected payload')):
                with self.assertRaises(ValueError):frame.check_frame(s,f)

    def late(self,kind):
        p,f,i=self.fixture();s=snap.Snapshot();frame.check_frame(s,f)
        old=snap.identity;hit=False
        def mutate(path):
            nonlocal hit
            if not hit and inspect.currentframe().f_back.f_code.co_name=='finish':
                hit=True
                if kind=='regular':(p/'lib/late.cmi').write_text('late')
                elif kind=='alias':(p/'bin/tool').unlink();(p/'bin/tool').symlink_to('tool.opt')
                elif kind=='directory':(p/'lib/late').mkdir()
                elif kind=='fifo':os.mkfifo(p/'lib/late')
            return old(path)
        with patch.object(snap,'identity',new=mutate):
            with self.assertRaises((ValueError,FileNotFoundError)):s.finish()
        self.assertTrue(hit)
    def test_terminal_identity_hook_adds_regular(self):self.late('regular')
    def test_terminal_identity_hook_replaces_alias(self):self.late('alias')
    def test_terminal_identity_hook_adds_directory(self):self.late('directory')
    def test_terminal_identity_hook_adds_fifo(self):self.late('fifo')

class ExtraPipeline(fixture.CompletedPipelineTests):
    def rehash_receipts(self,build,dest,remove_path):
        # Internally consistent omission from every growing receipt and result:
        # only the independently reconstructed complete frame can reject it.
        result=json.loads((build/'remaining100-result.json').read_text())
        initial=json.loads((build/'inputs.json').read_text())
        initial['inputs'].pop(remove_path);fixture.js(build/'inputs.json',initial)
        result['inputs'].pop(remove_path)
        for entry in result['commands']:
            a=Path(entry['attempt']);req=json.loads((a/'request.json').read_text());rec=json.loads((a/'receipt.json').read_text())
            req['inputs'].pop(remove_path);rec['inputs'].pop(remove_path);fixture.js(a/'request.json',req)
            rec['evidence_files']['request.json']=fixture.sha(a/'request.json');fixture.js(a/'receipt.json',rec)
            entry['inputs_sha256']=contract.mapping_sha(rec['inputs']);entry['receipt_sha256']=fixture.sha(a/'receipt.json')
        fixture.js(build/'remaining100-result.json',result)

    def test_rehashed_omitted_nonhistorical_toolchain_input_rejected(self):
        cloud,build,dest,patches=self.fixture()
        self.rehash_receipts(build,dest,str(self.root/'prefix/lib/findlib.conf'))
        with contextlib.ExitStack()as stack:
            for p in patches:stack.enter_context(p)
            with self.assertRaisesRegex(ValueError,'initial immutable inventory'):audit.verify(build,dest)

    def test_rehashed_changed_frame_boundary_rejected(self):
        cloud,build,dest,patches=self.fixture()
        for name in ('inputs.json','remaining100-result.json'):
            d=json.loads((build/name).read_text());d['selected_toolchain_frame_sha256']='0'*64;fixture.js(build/name,d)
        with contextlib.ExitStack()as stack:
            for p in patches:stack.enter_context(p)
            with self.assertRaisesRegex(ValueError,'scope/boundary'):audit.verify(build,dest)

    def test_late_nonhistorical_file_same_bytes_new_inode(self):
        def mutate(cloud,build,dest):
            target=self.root/'prefix/lib/findlib.conf';replacement=self.root/'replacement';replacement.write_bytes(target.read_bytes());replacement.replace(target)
        with self.assertRaises(ValueError):self.run_fixture(mutate)

    def test_late_prefix_directory_alias_rejected(self):
        def mutate(cloud,build,dest):
            (self.root/'prefix/lib').rename(self.root/'lib-real')
            (self.root/'prefix/lib').symlink_to(self.root/'lib-real',target_is_directory=True)
        with self.assertRaises(ValueError):self.run_fixture(mutate)

    def test_late_frame_helper_rejected(self):
        def mutate(cloud,build,dest):(cloud/'hol_remaining100_toolchain_frame_v1.py').write_text('changed helper')
        with self.assertRaises(ValueError):self.run_fixture(mutate)

suite=unittest.TestSuite(cls(n)for cls in (ExtraFrame,ExtraPipeline)for n in sorted(cls.__dict__)if n.startswith('test_'))
result=unittest.TextTestRunner(verbosity=2).run(suite)
print(json.dumps({'independent_cases':result.testsRun,'failures':len(result.failures),'errors':len(result.errors),
    'blocked_actual_access_attempts':BLOCKED,'actual_proof_tools_or_lock':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
raise SystemExit(0 if result.wasSuccessful()and not BLOCKED else 1)
