"""Independent read-only promise21 actual-artifact/export/retention endpoint review.
No compiler, HOL initializer, FIFO content access, signals or parent mutation.
"""
from pathlib import Path
import argparse,difflib,hashlib,importlib.util,json,re,subprocess,sys,tempfile
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def load(p):return json.loads(Path(p).read_text())
def ref(e):
 assert sha(e['path'])==e['sha256'];return Path(e['path'])
def run(cmd,timeout=180):
 r=subprocess.run(cmd,capture_output=True,text=True,timeout=timeout);assert r.returncode==0,(r.stdout,r.stderr);return json.loads(r.stdout)
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);a=ap.parse_args();out=Path(a.output);assert not out.exists()
M=L/'hol-native-promise-protocol-endpoint-plan-v1.json';assert sha(M)=='23940dbf6fb9e217b0b55ba747571fd3bb45c6034a6660f77f82dc357d2c1bdf';m=load(M)
C=ref(m['proof_checkpoint']);c=load(C);P=ref(m['proof_proposal']);q=load(P);p=load(ref(q['base_proposal']));p.update(q['overrides']);p['limits']=q['limits']
assert c['proposal_sha256']==sha(P)and c['status']=='native_promise_protocol_proof_ready_pending_independent_review'
assert c['new_parent_retained']and c['child_actual_exit_verified']and c['old_parent_never_signalled']and c['native14_preserved']
assert c['linux48_terminal_historical']and not c['linux_liveness_or_restoration_claim']
assert c['guard_stop']is None and c['exception']is None and c['cleanup']==[]
assert c['closed_exports']==21 and c['source_axioms']==3 and c['limits']==p['limits']==dict(seconds=180,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=4194304)
assert c['new_baseline_units']==p['expected_baseline_units']and len(c['new_baseline_units'])==433
for path,e in m['archive'].items():assert sha(path)==sha(e['source'])==e['sha256']
recipepath=ref(m['recipe']);recipe=load(recipepath);result=load(ref(m['recipe_result']))
assert result['recipe_sha256']==sha(recipepath)and result['status']=='one_proof_returned_success_pending_independent_endpoint_review'and not result['automatic_retry_performed']and not result['acceptance_promotion_performed']
assert [x['name']for x in result['stages']]==['source','controls','proof']and result['new_parent_identity']==c['new_parent_identity']
V=ref(recipe['validator']);assert sha(V)=='c64aba94f5917cc000de69aaf00eeaccab59b891473e3efb0f4336d4ed38eede'
spec=importlib.util.spec_from_file_location('promise_endpoint_artifacts',V);v=importlib.util.module_from_spec(spec);spec.loader.exec_module(v)
i,s,ct,pt=v.inputs(recipe);stages=recipe['stages']
for stage,record in zip(stages,result['stages']):
 assert str(ref(record['receipt']))==stage['receipt']and str(ref(record['wrapper']))==stage['wrapper']
 w=load(stage['wrapper']);assert w['helper_exit_code']==0 and w['helper_reaped']and w['remaining_helper_group']==[]and w['helper_group_readback_error']is None and w['exception']is None and not w['stop_forwarded_to_exact_helper']
 assert w['status']=='single_recipe_helper_terminal'and w['stage']==stage['name']and not w['automatic_retry_performed']and not w['acceptance_promotion_performed']
 assert sha(w['raw_checkpoint'])==w['raw_checkpoint_sha256']==w['durable_checkpoint_sha256']==sha(stage['receipt'])
 assert w['stdoutstderr']==stage['stdoutstderr']and sha(w['stdoutstderr'])==w['stdoutstderr_sha256']
sa=v.source_actual(recipe,stages[0]['receipt'],stages[0]['wrapper']);ca=v.controls_actual(recipe,stages[0]['receipt'],stages[1]['receipt'],stages[1]['wrapper'])
assert sa==load(recipe['source_artifact_review'])and ca==load(recipe['controls_artifact_review'])
assert sa['crc_comparisons']==598 and ca['crc_comparisons']==770 and ca['ordered_objects']==4 and ca['exact_auditor21_conclusions_unchanged']
# Reconstruct the only allowed measured-field additions exactly.
def additions(*paths):
 d={}
 for path in paths:
  path=Path(path);d[str(path)]=sha(path)
  if path.name.endswith('checkpoint.json'):
   for f,h in load(path).get('artifacts',{}).items():assert sha(f)==h;d[f]=h
 return d
extra=dict(recipe['files']);extra[str(recipepath)]=sha(recipepath)
extra.update(additions(stages[0]['receipt'],stages[0]['wrapper'],recipe['source_artifact_review'],stages[0]['stdoutstderr']))
cq=load(i['future_control_proposal']);assert v.derivative(ct,cq,i['controls_allowed_actual_fields'],extra)
assert cq['actual_source_receipt']==dict(path=stages[0]['receipt'],sha256=sha(stages[0]['receipt']))
extra.update(additions(stages[1]['receipt'],stages[1]['wrapper'],i['future_control_proposal'],recipe['controls_artifact_review'],stages[1]['stdoutstderr']))
assert v.derivative(pt,q,i['proof_allowed_actual_fields'],extra)
pins=v.pins(q,load(ref(q['base_proposal'])))
source=ref(s['source']).read_text();terms=v.TERMS.findall(source);assert len(terms)==21
expected=[('Source_actual_promise_protocol.'+n,t)for n,t in terms];assert [n for n,t in expected]==p['expected_exports']
auditor=ref(ct['controls'][1]['source']);assert sha(auditor)=='44f0cd6d02e92370246c5ee2ff8ae998b488cc8fc5047af515a9e198fffb1375'
block='let native_promise_protocol_expected = [\n'+''.join('  ('+json.dumps(n)+', '+json.dumps(t)+');\n'for n,t in expected)+']\n'
audit=auditor.read_text();assert audit.count(block)==1 and 'aconv (concl th) (parse_term expected_text)'in audit and 'hyp th <> [] || frees (concl th) <> []'in audit
assert 'List.length actual <> 3'in audit and 'Native_core_audit.native_core_expected_axioms'in audit and 'native_session_check_closed_state ();'in audit
T=Path(tempfile.mkdtemp(prefix='conleche-promise-endpoint-review-'))
idlepath=L/'hol-native-promise-protocol-idle-v1.py';assert sha(idlepath)=='113ba70b707f669f394627f7e596c2f5f6512894bc6b2a2f0ef12f09e1543a92';idle=run([sys.executable,str(idlepath)])
assert idle['new_parent']==c['new_parent_identity']and idle['baseline_units']==433 and idle['closed_exports']==21 and idle['source_axioms']==3
freepath=ref(m['raw_free_decoder']);oldfree=ref(m['raw_free_decoder_original']);freecode=oldfree.read_text().replace('assert len(data)==3','assert len(data)==21').replace("'export_count':3","'export_count':21")
assert freepath.read_text()==freecode and ref(m['raw_free_decoder_diff']).read_text()==''.join(difflib.unified_diff(oldfree.read_text().splitlines(True),freecode.splitlines(True),fromfile=str(oldfree),tofile=str(freepath)))
free=run([sys.executable,str(freepath),'--ledger',c['export_ledger'],'--ledger-sha256',c['export_ledger_sha256']],30)
assert free['export_count']==21 and free['nonclosed_exports']==[]and free['pure_decoder_regression_cases']==11 and [x['name']for x in free['exports']]==p['expected_exports']
request=Path(p['request_directory'])/'request.txt';encoded=('\t'.join(p['load_objects'])+'\n').encode()
assert request.read_bytes()==encoded and len(encoded)==672 and sha(request)==p['request_sha256']==c['request_sha256']
write=c['request_write_state'];assert c['request_frame_complete']and write['offset']==c['request_bytes']==672
position=0
for x in write['calls']:assert x['offset']==position and 0<=x['count']<=x['requested']<=c['pipe_buf'];position+=x['count']
assert position==672
for event in write['events']:assert event['event']in ['EAGAIN','EINTR']and 0<=event['offset']<672
assert c['acknowledged_identity']==c['child_identity']
initial=c['initial_host_sample'];assert initial['actual_free_kib']>=4194304 and initial['pressure_free_percent']>=20
samples=c['samples'];assert samples and all(x['seconds']<=c['elapsed_seconds']for x in samples)and all(x['seconds']<=y['seconds']for x,y in zip(samples,samples[1:]))
peak=max(x['new_groups_rss_kib']for x in samples);minimum_free=min([initial['actual_free_kib']]+[x['host']['actual_free_kib']for x in samples]);minimum_percent=min([initial['pressure_free_percent']]+[x['host']['pressure_free_percent']for x in samples])
assert peak==c['peak_new_groups_rss_kib']<=1048576 and minimum_free==c['minimum_actual_free_kib']>=2097152 and minimum_percent==c['minimum_pressure_free_percent']>=20 and c['elapsed_seconds']<180
for sample in samples:assert sum(x['rss_kib']for x in sample['processes'])==sample['new_groups_rss_kib']and not any(x['pid']==3731 for x in sample['processes'])
parentspath=L/'hol-native-promise-protocol-retained-parents-review-v1.py';assert sha(parentspath)=='7e429321fd98d0130e8915ec26290217817c23b55efb51d5dcb64e8366ef4024'
parentsout=T/'parents15.json';run([sys.executable,str(parentspath),'--output',str(parentsout)]);parents=load(parentsout)
assert parents['native_count']==15 and parents['linux_terminal_count']==48 and parents['linux_live_count_claimed']==0 and parents['complete_failed_request_chain']==c['preservation_boundary']['failed_promise_boundaries']
assert parents['new_promise_birth_prefix_and_success_checked']==idle and parents['no_unreviewed_trailing_log']
assert sha(parentsout)=='81d09f1a2e682786c1964fc81a14163acf7a9ab55b064b9956d3de88c1ae5411'
for d in stages:
 w=load(d['wrapper']);raw=subprocess.check_output(['/bin/ps','-axo','pid=,pgid='],text=True,timeout=10)
 assert not any(len(x:=line.split())==2 and int(x[1])==w['helper_pid']for line in raw.splitlines())
warnings=[line for line in Path(c['target_log']).read_text().splitlines()if 'Warning' in line]
r=dict(status='native_promise_protocol21_endpoint_read_only_review_passed_pending_root_acceptance',plan_sha256=sha(M),checkpoint_sha256=sha(C),proposal_sha256=sha(P),reviewer_sha256=sha(__file__),actual_proof_pins=len(pins),source_artifact_review=sa,controls_artifact_review=ca,raw_free_variable_review=free,exact21_expected_conclusion_audit=True,exact3_source_axiom_audit=True,definition_closure_audit=True,complete_write_ledger=write,idle=idle,current_parent_review=parents,current_parent_review_sha256=sha(parentsout),fresh_source_units=1,loaded_objects=4,baseline_units=433,closed_exports=21,source_axioms=3,elapsed_seconds=c['elapsed_seconds'],peak_new_groups_rss_kib=peak,minimum_actual_free_kib=minimum_free,minimum_pressure_free_percent=minimum_percent,source_limits=s['limits'],controls_limits=ct['limits'],proof_limits=q['limits'],future_uninitialized_controller_exclusions=p['new_parent_uninitialized_globals_for_future_admission'],preserved_executed_failures=10,prelaunch10_separate=True,retention='15 exact native live identities;48 Linux identities terminal historical after external container exit; no restoration claim.',warnings_retained=warnings,scope=m['source_scope'],no_further_runtime_or_acceptance_action=True)
out.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(dict(status=r['status'],output=str(out),sha256=sha(out)),indent=2))
