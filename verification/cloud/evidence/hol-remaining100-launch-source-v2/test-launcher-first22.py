"""Fictional outer-gate tests. Never run actual preflight, proof job or lock."""
import copy,datetime,hashlib,importlib.util,json,os,sys,tempfile,types,unittest
from pathlib import Path
from unittest.mock import patch
ROOT=Path(__file__).resolve().parents[4];C=ROOT/'verification/cloud';HERE=Path(__file__).parent
sys.path.insert(0,str(C))
def deny(event,args):
 if event in ('subprocess.Popen','os.system','os.fork','os.posix_spawn'):raise AssertionError('process forbidden')
 if event in ('open','os.scandir','os.listdir')and args and isinstance(args[0],(str,bytes,os.PathLike))and ('/workspace/.proof-native'in os.fsdecode(args[0])or os.fsdecode(args[0]).startswith(('/proc','/sys/'))):raise AssertionError('actual process/proof/native read forbidden')
sys.addaudithook(deny)
spec=importlib.util.spec_from_file_location('outer_candidate',C/'evidence/launch-hol-remaining100-actual-v2.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def js(path,data):path.write_text(json.dumps(data,sort_keys=True)+'\n')

class Fixtures(unittest.TestCase):
 def setUp(self):
  self.tmp=tempfile.TemporaryDirectory();self.root=Path(self.tmp.name)
  self.lock=patch('fcntl.flock',side_effect=AssertionError('lock forbidden'));self.lock.start()
 def tearDown(self):self.lock.stop();self.tmp.cleanup()
 def gate(self,label='native',session=2970):
  root=self.root/label;root.mkdir();log=root/'outer.log';log.write_text('outer log')
  gate={'collection_path':str(root/'collection.json'),'collection_schema':label+'_collection','outcome_path':str(root/'outcome.json'),
    'outcome_schema':label+'_outcome','argv':['python3',label],'outer_log':str(log),'expected_session_id':session}
  outcome={'schema':gate['outcome_schema'],'started_utc':'2026-01-01T00:00:00+00:00','finished_utc':'2026-01-01T00:00:01+00:00',
    'outer_exit_code':0,'command_argv':gate['argv'],'outer_log':str(log),'proof_acceptance':False,'full_port_complete':False}
  collection={'schema':gate['collection_schema'],'recorded_utc':'2026-01-01T00:00:02+00:00','session_id':2970 if session is None else session,
   'tool_result':{'exit_code':0,'output':json.dumps(outcome),'chunk_id':'abc','wall_time_seconds':0.001,'incidental':'retained'},'proof_acceptance':False,'full_port_complete':False}
  js(Path(gate['outcome_path']),outcome);js(Path(gate['collection_path']),collection)
  return gate,outcome,collection
 def receipt(self):
  a=self.root/'attempt';a.mkdir();request={'schema':1,'status':'not_started','exit_code':None,'failure':None,
    'command':['fixture-tool'],'cwd':str(self.root),'inputs':{},'expected_outputs':[],'executable':{'path':'fixture'},'runner_sha256':m.contract.RUNNER_SHA,
    'policy':{'timeout_seconds':1},'proof_acceptance':False,'full_port_complete':False}
  js(a/'request.json',request)
  receipt={**request,'status':'command_passed_not_proof_accepted','exit_code':0,'outputs':{},'leader':{'pid':123,'pgrp':123,'start_ticks':1},
    'evidence_files':{'request.json':sha(a/'request.json')}}
  js(a/'receipt.json',receipt)
  return a,request,receipt

class CollectionTests(Fixtures):
 def test_exact_collected_zero_with_incidental_fields(self):
  gate,out,col=self.gate();s=m.Snapshot();self.assertEqual(m.collected(s,gate),(col,out));s.finish()
 def test_pending_future_session_identity_is_not_fabricated(self):
  gate,out,col=self.gate(session=None);col['session_id']=400;js(Path(gate['collection_path']),col);m.collected(m.Snapshot(),gate)
 def test_outcome_alone_cannot_establish_completion(self):
  gate,out,col=self.gate();Path(gate['collection_path']).unlink()
  with self.assertRaises(FileNotFoundError):m.collected(m.Snapshot(),gate)
 def test_wrong_collection_schema_or_session(self):
  gate,out,col=self.gate()
  for field,value in [('schema','other'),('session_id',2971),('session_id',True),('session_id',2970.0)]:
   bad=copy.deepcopy(col);bad[field]=value;js(Path(gate['collection_path']),bad)
   with self.assertRaises(ValueError):m.collected(m.Snapshot(),gate)
 def test_false_float_or_nonzero_exit_is_not_success(self):
  gate,out,col=self.gate()
  for value in [False,0.0,1,None]:
   bad=copy.deepcopy(col);bad['tool_result']['exit_code']=value;js(Path(gate['collection_path']),bad)
   with self.assertRaises(ValueError):m.collected(m.Snapshot(),gate)
 def test_stdout_must_equal_actual_outcome(self):
  gate,out,col=self.gate();col['tool_result']['output']='{}';js(Path(gate['collection_path']),col)
  with self.assertRaises(ValueError):m.collected(m.Snapshot(),gate)
 def test_argv_mismatch_rejected_even_matching_stdout(self):
  gate,out,col=self.gate();out['command_argv']=['unrelated'];col['tool_result']['output']=json.dumps(out);js(Path(gate['outcome_path']),out);js(Path(gate['collection_path']),col)
  with self.assertRaises(ValueError):m.collected(m.Snapshot(),gate)
 def test_duplicate_collected_exit_and_nonfinite_wall_time(self):
  gate,out,col=self.gate();p=Path(gate['collection_path']);text=p.read_text().replace('"exit_code": 0','"exit_code": 1, "exit_code": 0');p.write_text(text)
  with self.assertRaises(ValueError):m.collected(m.Snapshot(),gate)
  col['tool_result']['wall_time_seconds']=float('nan');js(p,col)
  with self.assertRaises(ValueError):m.collected(m.Snapshot(),gate)
 def test_collection_cannot_predate_finish(self):
  gate,out,col=self.gate();col['recorded_utc']='2025-01-01T00:00:00+00:00';js(Path(gate['collection_path']),col)
  with self.assertRaises(ValueError):m.collected(m.Snapshot(),gate)

class ReceiptTests(Fixtures):
 def test_exact_terminal_runner_request(self):
  a,q,r=self.receipt();self.assertEqual(m.terminal_receipt(m.Snapshot(),a/'receipt.json',q['command'],self.root),r)
 def test_exit_and_schema_primitive_types(self):
  a,q,r=self.receipt()
  for key,value in [('exit_code',False),('exit_code',0.0),('schema',True),('schema',1.0)]:
   bad=copy.deepcopy(r);bad[key]=value;js(a/'receipt.json',bad)
   with self.assertRaises(ValueError):m.terminal_receipt(m.Snapshot(),a/'receipt.json',q['command'],self.root)
 def test_wrong_group_identity(self):
  a,q,r=self.receipt();r['leader']['pgrp']=124;js(a/'receipt.json',r)
  with self.assertRaises(ValueError):m.terminal_receipt(m.Snapshot(),a/'receipt.json',q['command'],self.root)
 def test_wrong_command_or_request_bytes(self):
  a,q,r=self.receipt()
  with self.assertRaises(ValueError):m.terminal_receipt(m.Snapshot(),a/'receipt.json',['unrelated'],self.root)
  (a/'request.json').write_text('{}')
  with self.assertRaises(ValueError):m.terminal_receipt(m.Snapshot(),a/'receipt.json',q['command'],self.root)

class GuardAndGroupTests(Fixtures):
 def test_optimization_guard(self):
  m.optimization_guard(types.SimpleNamespace(optimize=0),{})
  for flags,env in [(1,{}),(2,{}),(0,{'PYTHONOPTIMIZE':'1'}),(0,{'PYTHONOPTIMIZE':'0'})]:
   with self.assertRaises(RuntimeError):m.optimization_guard(types.SimpleNamespace(optimize=flags),env)
 def test_existing_and_dangling_destinations_rejected(self):
  p=self.root/'existing';p.write_text('old');link=self.root/'broken';link.symlink_to(self.root/'missing')
  for q in (p,link):
   with self.assertRaises(ValueError):m.fresh([q])
  self.assertEqual(p.read_text(),'old')
 def proc_row(self,pid,group):
  folder=self.root/str(pid);folder.mkdir();fields=['S','1',str(group)]+['0']*16+['100']+['0']*3
  (folder/'stat').write_text(str(pid)+' (fixture command) '+' '.join(fields))
 def test_visible_groups_absent(self):
  self.proc_row(50,50);r=m.scan_groups([{'pgrp':123},{'pgrp':456}],self.root);self.assertEqual(r['members'],[])
 def test_even_zombie_or_reused_group_presence_refuses(self):
  self.proc_row(123,123)
  with self.assertRaises(ValueError):m.scan_groups([{'pgrp':123}],self.root)
 def test_unreadable_or_malformed_process_refuses(self):
  p=self.root/'5';p.mkdir();(p/'stat').write_text('malformed')
  with self.assertRaises(ValueError):m.scan_groups([{'pgrp':123}],self.root)
 def test_producer_plan_exact_and_future_anchors_null(self):
  plan=json.loads((C/'remaining100-root-outer-launch-plan-v2.json').read_text());producer=json.loads((C/'remaining100-linux-plan-v2.json').read_text())
  self.assertEqual(plan['argv'],producer['launch_argv']);self.assertEqual(plan['resource_policy']['minimum_admission_headroom_bytes'],8*2**30)
  self.assertEqual(plan['resource_policy']['minimum_free_disk_bytes'],4*2**30)
  self.assertIsNone(plan['predecessors']['promotion694']['expected_session_id']);self.assertIsNone(plan['predecessors']['promotion694']['actual_kernel_receipt_sha256'])
  self.assertFalse(plan['actual_job_started']);self.assertFalse(plan['authorized'])

class FailurePreservationTests(Fixtures):
 def invoke(self,error=None,code=0):
  paths={k:self.root/k.lower()for k in ('ROOT','OUT','BUILD','EVIDENCE','LOG')};paths['ROOT'].mkdir()
  patches=[patch.object(m,k,v)for k,v in paths.items()]
  plan={'argv':['fixture-producer']};preflight=patch.object(m,'preflight',side_effect=error,return_value=(plan,{}, {'proof_acceptance':False,'full_port_complete':False}))
  child=patch.object(m.subprocess,'call',return_value=code)
  for p in patches:p.start()
  preflight.start();mock=child.start()
  try:
   with self.assertRaises(SystemExit)as terminal:m.main()
  finally:
   child.stop();preflight.stop()
   for p in reversed(patches):p.stop()
  return paths,mock,terminal.exception.code
 def test_preflight_failure_preserved_without_producer(self):
  paths,mock,exitcode=self.invoke(ValueError('fixture refusal'));self.assertFalse(mock.called);self.assertEqual(exitcode,1)
  self.assertTrue((paths['OUT']/'launch-failure.json').is_file());self.assertFalse(paths['LOG'].exists())
  self.assertIsNone(json.loads((paths['OUT']/'outer-outcome.json').read_text())['producer_exit_code'])
 def test_nonzero_child_exit_preserved(self):
  paths,mock,exitcode=self.invoke(code=7);self.assertEqual(exitcode,7);self.assertEqual(mock.call_count,1)
  out=json.loads((paths['OUT']/'outer-outcome.json').read_text());self.assertEqual(out['producer_exit_code'],7);self.assertFalse(out['proof_acceptance'])
 def test_success_is_not_proof_acceptance_or_collection(self):
  paths,mock,exitcode=self.invoke(code=0);self.assertEqual(exitcode,0)
  out=json.loads((paths['OUT']/'outer-outcome.json').read_text());self.assertEqual(out['command_argv'],['fixture-producer']);self.assertFalse(out['proof_acceptance']);self.assertFalse((paths['OUT']/'outer-session-collection.json').exists())

if __name__=='__main__':
 suite=unittest.defaultTestLoader.loadTestsFromModule(sys.modules[__name__]);r=unittest.TextTestRunner(verbosity=2).run(suite)
 record={'schema':'hol_remaining100_outer_fixture_tests_v2','tests':r.testsRun,'failures':len(r.failures),'errors':len(r.errors),
  'actual_preflight_or_producer_executed':False,'actual_native_build_prefix_proc_or_memory_read':False,'proof_lock_acquired':False,'proof_acceptance':False,'full_port_complete':False}
 with (HERE/'tests.json').open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
 raise SystemExit(not r.wasSuccessful())
