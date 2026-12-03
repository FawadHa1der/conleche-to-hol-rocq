"""Root-only scoped recorder. No action until explicit prepare/commit invocation and exact proposal hash."""
from pathlib import Path
import argparse,hashlib,json,subprocess,datetime,sys
W=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight');R=W/'port';L=R/'verification/logs';S='rocq-parallel-worker-task-storage'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def load(p):return json.loads(Path(p).read_text())
a=argparse.ArgumentParser();a.add_argument('phase',choices=['prepare','commit']);a.add_argument('--proposal-sha256',required=True);a=a.parse_args()
P=L/(S+'-native-save-plan-v3.json');assert sha(P)=='abdfcb8c305b1f223de2d0a32072dc39f6c894c833014fb89123f220a67003b8';p=load(P)
proposal=Path(p['proposal']);assert sha(proposal)==a.proposal_sha256;q=load(proposal)
assert q['plan_sha256']==sha(P)and q['recorder_sha256']==sha(__file__)
assert sha(p['reviewer'])==q['reviewer_sha256']and sha(p['review_report'])==q['read_only_review_report_sha256']
for path,h in p['immutable_artifact_sha256'].items():assert sha(R/path)==h,path
for path,h in p['preserved_v2_metadata_sha256'].items():assert sha(R/path)==h,path
for path,row in p['outputs'].items():assert sha(row['candidate'])==row['sha256'],path
cp=load(p['outputs'][p['checkpoint']]['candidate']);assert cp['module_count']==len(cp['objects'])==4422 and cp['assumption_categories']=='all four empty'
assert cp['full_port_complete']is False and cp['final_recursive_audit_required']and cp['fully_recursive_audited_module_count']==3299
for name,row in cp['objects'].items():
 assert sha(R/'rocq'/(name+'.v'))==row['source_sha256'],name
 for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(W/'.proof-native/build'/(name+ext))==row[key],(name,ext)
# Exact host-retained library inputs; no old Linux container or path is consulted.
old='/usr/lib/aarch64-linux-gnu/ocaml/5.4.1/coq/';assert len(cp['installed_library_inventory'])==703
for path,h in cp['installed_library_inventory'].items():assert path.startswith(old)and sha(W/'.proof-native/linux-coqlib'/path[len(old):])==h,path
stage=p['exact_stage_paths'];assert len(stage)==len(set(stage))==p['stage_path_count']==117
stagefile=R/p['stage_file'];applied=R/p['post_prepare_receipt']
if a.phase=='prepare':
 for path,h in p['baseline_shared_sha256'].items():assert sha(R/path)==h,path
 assert not(R/p['checkpoint']).exists()and not applied.exists()and not stagefile.exists()
 # All checks precede the first shared-file mutation. The bytes are separately reviewed candidates.
 for path,row in p['outputs'].items():
  (R/path).write_bytes(Path(row['candidate']).read_bytes());assert sha(R/path)==row['sha256'],path
 receipt={'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'Root applied reviewed main4422 candidate bytes; not yet a Git commit','plan_sha256':sha(P),'save_proposal_sha256':sha(proposal),'recorder_sha256':sha(__file__),'review_report_sha256':sha(p['review_report']),'outputs':{path:row['sha256']for path,row in p['outputs'].items()},'old_global_hashes':p['baseline_shared_sha256'],'source_object_pairs':4422,'library_objects':703,'global_unrelated_index_repair_performed':False,'full_port_complete':False,'final_recursive_audit_required':True}
 applied.write_text(json.dumps(receipt,indent=2)+'\n');stagefile.write_bytes(('\0'.join(stage)+'\0').encode())
 print('MAIN4422_RECORD_PREPARED: 117 exact stage paths; shared candidates applied; no Git, compiler, checker, Docker or parent action',flush=True)
else:
 assert stagefile.read_bytes()==('\0'.join(stage)+'\0').encode()
 for path,row in p['outputs'].items():assert sha(R/path)==row['sha256'],path
 receipt=load(applied);assert receipt['plan_sha256']==sha(P)and receipt['save_proposal_sha256']==sha(proposal)and receipt['recorder_sha256']==sha(__file__)
 assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=R,text=True).strip()==p['expected_git_head_reported_by_root']
 assert not subprocess.check_output(['git','diff','--cached','--name-only'],cwd=R,text=True).strip()
 subprocess.run(['git','add','--pathspec-from-file='+p['stage_file'],'--pathspec-file-nul'],cwd=R,check=True)
 actual=set(filter(None,subprocess.check_output(['git','diff','--cached','--name-only','-z'],cwd=R).decode().split('\0')));assert actual<=set(stage),actual-set(stage)
 # Verify exact main source boundary plus this save's candidates, not unrelated HOL global-index entries.
 expected={**{path:h for path,h in load(R/'verification/RESULTS.json')['latest_rocq_source_sha256'].items()},**{path:sha(R/path)for path in stage}}
 assert len(load(R/'verification/RESULTS.json')['latest_rocq_source_sha256'])==4424
 process=subprocess.Popen(['git','cat-file','--batch'],cwd=R,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
 try:
  for path,h in expected.items():
   process.stdin.write((':'+path+'\n').encode());process.stdin.flush();head=process.stdout.readline().decode().split();assert len(head)==3 and head[1]=='blob',path
   data=process.stdout.read(int(head[2]));assert process.stdout.read(1)==b'\n'and hashlib.sha256(data).hexdigest()==h,path
  process.stdin.close();assert process.wait()==0
 finally:
  if process.poll()is None:process.terminate();process.wait()
 # Keep raw logs byte-exact; check current source/registration whitespace explicitly.
 subprocess.run(['git','-c','core.whitespace=blank-at-eol,blank-at-eof,space-before-tab','diff','--cached','--check','--','rocq/SourceParallelWorkerTaskStore.v','rocq/SourceParallelStoredTaskEffects.v','rocq/verify.sh'],cwd=R,check=True)
 # _CoqProject retains its inherited blank final separator, with other whitespace still checked.
 subprocess.run(['git','-c','core.whitespace=blank-at-eol,space-before-tab','diff','--cached','--check','--','rocq/_CoqProject'],cwd=R,check=True)
 print('MAIN4422_EXACT_SAVE_CANDIDATES_VERIFIED',len(expected),'indexed hashes',len(stage),'stage paths',len(actual),'changed paths; unrelated HOL index not asserted',flush=True)
 subprocess.run(['git','commit','-m','Check source worker completion and stored task observations'],cwd=R,check=True)
