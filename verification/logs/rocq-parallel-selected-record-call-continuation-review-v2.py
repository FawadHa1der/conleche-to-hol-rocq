"""Read-only bounded development admission; no compiler, proof, or parent action."""
from pathlib import Path
import argparse,ast,hashlib,json,re,os,types,copy
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';N=W/'.proof-native';S='rocq-parallel-selected-record-call'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
load=lambda p:json.loads(Path(p).read_text())
a=argparse.ArgumentParser();a.add_argument('--output',required=True);a=a.parse_args();out=Path(a.output);assert not out.exists()
Q=L/(S+'-continuation-proposal-v2.json');assert sha(Q)=='496458abbb4b81e6321f5ebae545d9230db880961663a9fe684cf08de1372d91';q=load(Q)
H=L/(S+'-continuation-v2.py');assert sha(H)=='648ac2ddf6c07a3d0a13b460452b13d9321b537d80884413cff5cbe52df3e398';code=H.read_text();tree=ast.parse(code)
Q1=Path(q['preserved_unlaunched_v1']['proposal']);H1=Path(q['preserved_unlaunched_v1']['helper']);assert sha(Q1)==q['preserved_unlaunched_v1']['proposal_sha256']=='1dfafaa2b59c4f048dfc6a9ba05ef9d7a550a7517eafa67b1f459c2d66b8e3d1';assert sha(H1)==q['preserved_unlaunched_v1']['helper_sha256']=='715e9d803a542b8765d1018c47e351b6ae5313d16d85ee2ff030391ab4493693'
expected=H1.read_text().replace('continuation-proposal-v1.json','continuation-proposal-v2.json').replace(sha(Q1),sha(Q))
expected=expected.replace(" path=L/(S+f'-firstcheck-attempt{attempt}-checkpoint.json');f=json.loads(path.read_text())"," receipt_path=L/(S+f'-firstcheck-attempt{attempt}-checkpoint.json');f=json.loads(receipt_path.read_text())")
expected=expected.replace("  for path,h in f['source_snapshots'].items():assert sha(path)==h,path","  for snapshot_path,h in f['source_snapshots'].items():assert sha(snapshot_path)==h,snapshot_path")
expected=expected.replace("prior_attempts[str(attempt)]={'receipt':str(path),'receipt_sha256':sha(path)","prior_attempts[str(attempt)]={'receipt':str(receipt_path),'receipt_sha256':sha(receipt_path)")
assert code==expected
P=Path(q['baseline_firstcheck_proposal']);assert sha(P)==q['baseline_firstcheck_proposal_sha256']=='d17a5900bed684ca32dd0fba41a4edc6c0c96caafc270e66a920e896bcbb1cc8';p=load(P)
B=Path(p['strict_builder']);assert sha(B)==p['strict_builder_sha256']==q['strict_builder_sha256']=='5d5f4fc2fa0cb9830101d0e866c76fe90a46bf6a2cc88de13fc1774aae88d5cb'
assert q['guards']==p['guard_policy']==dict(per_compiler_seconds=300,compiler_rss_kib=12582912,system_memory_free_percentage_floor=20,actual_free_kib_admission_floor=None,OCAMLRUNPARAM='o=1')
assert q['attempt_count_total_maximum']==6 and q['first_attempt_already_consumed']==1
for path,h in {**p['preserved_evidence'],**q['preserved_evidence']}.items():assert sha(path)==h,path
base=Path(q['baseline_wrapper']);assert sha(base)==q['baseline_wrapper_sha256']=='fdbfc929d8fb7d0c8a64f5215274df3c2b57a33f37d4f11824d9c0f2180e8b5f'
oldbody=base.read_text()[base.read_text().index("prior=R/p['prior_checkpoint']"):]
body=code[code.index("prior=R/p['prior_checkpoint']"):];start=body.index('\nd.update(continuation_proposal_sha256=');end=body.index('\nif percent<20:',start)
assert body[:start]+body[end:]==oldbody
functions=[node for node in tree.body if isinstance(node,ast.FunctionDef)]
namespace={'re':re};exec(compile(ast.Module(body=functions,type_ignores=[]),str(H),'exec'),namespace)
mask=namespace['mask'];skeleton=namespace['skeleton']
assert p['sources']==q['sources']and p['new_modules']==q['source_order']
changed_proofs={}
for name,row in q['sources'].items():
 original=row['source_text'];current=Path(row['path']).read_text();assert sha(row['path'])==q['initial_repair_sources'][name]
 assert skeleton(original)==skeleton(current)
 def bodies(text):
  matches=list(re.finditer(r'\bProof\.(.*?)\bQed\.',mask(text),re.S));return[text[m.start(1):m.end(1)]for m in matches]
 before=bodies(original);after=bodies(current);changed_proofs[name]=[i+1 for i,(x,y)in enumerate(zip(before,after))if x!=y]
 assert not re.search(r'\b(?:Axiom|Axioms|Admitted|admit|Admit|Parameter|Abort|Defined|Save)\b',mask(current))
 assert not(N/'build'/(name+'.vo')).exists()
assert changed_proofs=={'SourcePromiseRecordReplyShape':[3,4],'SourcePromiseSelectedRecordCall':[]}
# Exact staged-unfold repair, not an arbitrary proof body replacement in the first continuation.
old=q['sources']['SourcePromiseRecordReplyShape']['source_text'];new=old
new=new.replace(' destruct command;cbn[SourcePromiseRecordCall.action SourcePromiseFineRecordAction.run\n  SourceInstallPublicationControl.get SourceInstallPublicationControl.take].\n - destruct(SourceTypedRefHistory.invoke _ bool owner SourceTypedRefHistory.Get',' destruct command;unfold SourcePromiseRecordCall.action,SourcePromiseFineRecordAction.run.\n - unfold SourceInstallPublicationControl.get.\n   destruct(SourceTypedRefHistory.invoke _ bool owner SourceTypedRefHistory.Get')
new=new.replace(' - destruct(SourceTypedRefHistory.invoke _ bool owner(SourceTypedRefHistory.ModifyGet',' - unfold SourceInstallPublicationControl.take.\n   destruct(SourceTypedRefHistory.invoke _ bool owner(SourceTypedRefHistory.ModifyGet')
new=new.replace(' cbn[SourcePromiseFineRecordAction.run SourceInstallPublicationControl.get\n  SourceInstallPublicationControl.take SourceInstallPublicationControl.publish]in Run.\n - destruct(SourceTypedRefHistory.invoke _ bool actor SourceTypedRefHistory.Get',' unfold SourcePromiseFineRecordAction.run in Run.\n - unfold SourceInstallPublicationControl.get in Run.\n   destruct(SourceTypedRefHistory.invoke _ bool actor SourceTypedRefHistory.Get')
new=new.replace(' - destruct(SourceTypedRefHistory.invoke _ bool actor(SourceTypedRefHistory.ModifyGet',' - unfold SourceInstallPublicationControl.take in Run.\n   destruct(SourceTypedRefHistory.invoke _ bool actor(SourceTypedRefHistory.ModifyGet')
new=new.replace(' - destruct(SourceInstallPublicationControl.ticket SourceParallelInstallBody.Packet cell)as[|holder|holder|];try discriminate.',' - unfold SourceInstallPublicationControl.publish in Run.\n   destruct(SourceInstallPublicationControl.ticket SourceParallelInstallBody.Packet cell)as[|holder|holder|];try discriminate.')
assert new==Path(q['sources']['SourcePromiseRecordReplyShape']['path']).read_text()
C=R/p['prior_checkpoint'];assert sha(C)==p['prior_checkpoint_sha256']==q['prior_checkpoint_sha256']=='82c6719b8426d9deab5699a48d2fef1d61a21447dea1d390d5868e773efa9d9d';c=load(C)
assert c['module_count']==len(c['objects'])==4430 and c['assumption_categories']=='all four empty'
for path,h in {**c['transcription_files'],**c['files']}.items():assert sha(R/path)==h,path
for name,row in c['objects'].items():
 assert sha(R/'rocq'/(name+'.v'))==row['source_sha256'],name
 for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(N/'build'/(name+ext))==row[key],(name,ext)
oldlib='/usr/lib/aarch64-linux-gnu/ocaml/5.4.1/coq/';assert len(c['installed_library_inventory'])==703
for path,h in c['installed_library_inventory'].items():assert path.startswith(oldlib)and sha(N/'linux-coqlib'/path[len(oldlib):])==h,path
prov=Path(p['native_provenance']);assert sha(prov)==p['native_provenance_sha256'];inventory=load(prov)['native_artifact_sha256'];assert len(inventory)==3705
for path,h in p['selected_compiler_runtime_sha256'].items():assert sha(path)==h==inventory[path]
assert sha(p['python_executable']['path'])==p['python_executable']['sha256']
for key,value in p['inherited_relevant_variables_expected'].items():assert os.environ.get(key)==value,key
f=load(L/(S+'-firstcheck-attempt1-checkpoint.json'));assert f['helper_exit_code']==1 and f['helper_exited_and_reaped']and f['passed_modules']==[]
assert sha(L/(S+'-firstcheck-attempt1-checkpoint.json'))=='0ca4a65adae25c06446f8e6557069b70357824506cf95fbf004584c11fc546ee'
assert sha(L/(S+'-firstcheck-attempt1.log'))==f['log_sha256']=='32ce6baea35aac07f1f8c4e80cd6f7220d0ac6c60fb44340167a331f123aafe1'
for attempt in range(2,7):
 for suffix in ['.log','-checkpoint.json','-stdoutstderr.log']:assert not(L/(S+f'-firstcheck-attempt{attempt}'+suffix)).exists()
 for name in q['source_order']:assert not(L/(S+f'-attempt{attempt}-'+name+'.v')).exists()
assert '2<=a.attempt<=6'in code and code.count('child=subprocess.run(command,cwd=W)')==1
assert "f['helper_exit_code']!=0"in code and "'RESOURCE STOP'not in text and 'MONITOR ERROR'not in text"in code
assert "('outside proof edit',name)"in code and "('passed source changed',name)"in code and "('unrecorded VO',name)"in code
parents={child:node for node in ast.walk(tree)for child in ast.iter_child_nodes(node)}
calls=[node for node in ast.walk(tree)if isinstance(node,ast.Call)and isinstance(node.func,ast.Name)and node.func.id=='verify_retained'];assert len(calls)==2 and all(isinstance(parents[node],ast.Expr)for node in calls)
# Execute only the metadata ledger loop with in-memory paths; no subprocess or filesystem operations.
loop=next(node for node in tree.body if isinstance(node,ast.For)and isinstance(node.target,ast.Name)and node.target.id=='attempt')
compiled=compile(ast.Module(body=[loop],type_ignores=[]),'<isolated-ledger-loop>','exec')
def exercise(next_attempt,mutation=None):
 data={};digests={};logs={}
 for attempt in range(1,next_attempt):
  receipt='/L/'+S+f'-firstcheck-attempt{attempt}-checkpoint.json';log='/L/'+S+f'-firstcheck-attempt{attempt}.log'
  row={'helper_exited_and_reaped':True,'helper_exit_code':1,'log_sha256':'log'+str(attempt),'passed_modules':['A']if attempt==2 else[],'outputs':{'A':{'.v':'sourceA','.vo':'objectA'}}}
  if attempt>1:row.update(continuation_proposal_sha256='Q',continuation_helper_sha256='H',source_snapshots={'/snapshot'+str(attempt)+'A':'snapshotA','/snapshot'+str(attempt)+'B':'snapshotB'})
  data[receipt]=row;digests[receipt]='receipt'+str(attempt);logs[log]='ordinary failure';digests[log]=row['log_sha256']
  if attempt>1:digests.update(row['source_snapshots'])
 if mutation:mutation(data,digests,logs)
 class MemoryPath:
  def __init__(self,path):self.path=str(path)
  def __truediv__(self,part):return MemoryPath(self.path+'/'+str(part))
  def __str__(self):return self.path
  def read_text(self):return json.dumps(data[self.path])if self.path in data else logs[self.path]
 env={'L':MemoryPath('/L'),'S':S,'a':types.SimpleNamespace(attempt=next_attempt),'json':json,'Path':MemoryPath,'q':{'source_order':['A','B']},'Q':'/Q','__file__':'/H','sha':lambda path:{'/Q':'Q','/H':'H',**digests}[str(path)],'passed':{},'prior_attempts':{}}
 exec(compiled,env)
 for attempt,row in env['prior_attempts'].items():assert row['receipt']=='/L/'+S+f'-firstcheck-attempt{attempt}-checkpoint.json'and row['receipt_sha256']=='receipt'+attempt
 return env
assert exercise(2)['passed']=={};assert exercise(3)['passed']=={'A':{'source_sha256':'sourceA','object_sha256':'objectA'}};assert len(exercise(6)['prior_attempts'])==5
for mutation in [lambda d,h,l:d[next(iter(d))].update(helper_exit_code=0),lambda d,h,l:l.update({next(iter(l)):'RESOURCE STOP'}),lambda d,h,l:h.update({'/snapshot2A':'wrong'})]:
 try:exercise(3,mutation)
 except AssertionError:pass
 else:raise AssertionError('adversarial ledger test accepted')
result={'status':'bounded_reply_call_continuation_v2_read_only_review_passed_no_compiler','proposal_sha256':sha(Q),'helper_sha256':sha(H),'reviewer_sha256':sha(__file__),'baseline_proposal_sha256':sha(P),'prior_checkpoint_sha256':sha(C),'sources':q['initial_repair_sources'],'changed_proof_bodies':changed_proofs,'frozen_definitions_statements_imports_exact':True,'six_total_attempts_including_failed_first':True,'one_strict_builder_per_invocation':True,'strict_builder_byte_exact':True,'underlying_wrapper_guard_execution_tail_exact_except_evidence_recording':True,'retained_verifier_void_calls_exact':True,'original4430pairs':4430,'copied_libraries':703,'runtime_selected_pins':4,'native_inventory':3705,'historical_failure_preserved':True,'v1_receipt_shadowing_bug_preserved_unexecuted':True,'v2_receipt_and_snapshot_variables_distinct':True,'ledger_regressions':6,'attempt2_to6_paths_absent':True,'guards':q['guards'],'no_compiler_proof_FIFO_parent_Docker_Git_or_shared_metadata_action':True,'full_port_complete':False,'independent_kernel_required':True}
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
