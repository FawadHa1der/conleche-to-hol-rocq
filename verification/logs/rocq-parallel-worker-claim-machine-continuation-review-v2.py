"""Read-only admission for attempts6-9. Does not launch any compiler or process."""
from pathlib import Path
import argparse,ast,hashlib,json,os,re
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';N=W/'.proof-native';S='rocq-parallel-worker-claim-machine'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
load=lambda p:json.loads(Path(p).read_text())
a=argparse.ArgumentParser();a.add_argument('--output',required=True);a=a.parse_args();out=Path(a.output);assert not out.exists()
Q=L/(S+'-continuation-proposal-v2.json');assert sha(Q)=='5a3a34da5dc745308fb0e7cbffec25e42367a65937c7d01cb7a7704abba7a344';q=load(Q)
H=L/(S+'-continuation-v2.py');assert sha(H)=='cdb6b5126652c3d99acdadff8496f0660cda7e3024b4b4caf48217090088c113';t=H.read_text();tree=ast.parse(t)
OldQ=Path(q['prior_continuation_proposal']);OldH=Path(q['prior_continuation_helper']);assert sha(OldQ)==q['prior_continuation_proposal_sha256']=='c82f343680c0fc6d6e82b570bedbf6ef88b8fdf2944e7676f21791adeb6b8466';assert sha(OldH)==q['prior_continuation_helper_sha256']=='5d31dce3469576d079e1a92ef322f0fa27cb77b0f21509cfb9c99a0e8477b434';oldq=load(OldQ)
expected=OldH.read_text().replace('-continuation-proposal-v1.json','-continuation-proposal-v2.json').replace(sha(OldQ),sha(Q))
expected=expected.replace("assert q['attempt_count_total_maximum']==5 and q['first_attempt_already_consumed']==1 and 2<=a.attempt<=5","assert q['attempt_count_total_maximum']==9 and q['prior_attempts_already_consumed']==5 and q['additional_invocations_maximum']==4 and 6<=a.attempt<=9")
expected=expected.replace("  assert f['continuation_proposal_sha256']==sha(Q) and f['continuation_helper_sha256']==sha(__file__)","  expected_proposal=q['prior_continuation_proposal_sha256'] if attempt<=5 else sha(Q)\n  expected_helper=q['prior_continuation_helper_sha256'] if attempt<=5 else sha(__file__)\n  assert f['continuation_proposal_sha256']==expected_proposal and f['continuation_helper_sha256']==expected_helper")
expected=expected.replace("assert len(passed)<len(q['source_order'])","assert len(passed)<len(q['source_order'])\nfor name,pair in q['frozen_six_passed_pairs'].items():assert passed.get(name)==pair,('frozen passed pair changed',name)").replace('if a.attempt==2:','if a.attempt==6:')
expected=expected.replace("p['sources']={name:current[name]for name in p['new_modules']}","assert p['new_modules']and set(p['new_modules'])<=set(q['only_remaining_modules'])\np['sources']={name:current[name]for name in p['new_modules']}").replace('attempt_count_total_maximum=5','attempt_count_total_maximum=9')
assert t==expected
P=Path(q['baseline_firstcheck_proposal']);assert sha(P)==q['baseline_firstcheck_proposal_sha256']=='4aa6ee91a7f042ffc4518970fc4dbe13b1ddc7da3c79294dbb39f6dfe60c86ad';p=load(P)
for key in['sources','source_order','allowed_changes','guards','strict_builder','strict_builder_sha256','prior_checkpoint','prior_checkpoint_sha256']:assert q[key]==oldq[key],key
assert p['sources']==q['sources']and p['new_modules']==q['source_order']and p['guard_policy']==q['guards']
assert q['attempt_count_total_maximum']==9 and q['prior_attempts_already_consumed']==5 and q['additional_invocations_maximum']==4
assert q['only_remaining_modules']==q['source_order'][6:]==['SourceParallelWorkerRecordAvailability','SourceParallelWorkerCounterAvailability']
for path,h in q['preserved_evidence'].items():assert sha(path)==h,path
assert set(oldq['preserved_evidence'])<=set(q['preserved_evidence'])
passed={};prior=[]
for num in range(1,6):
 receipt=L/(S+f'-firstcheck-attempt{num}-checkpoint.json');f=load(receipt);log=L/(S+f'-firstcheck-attempt{num}.log');text=log.read_text()
 assert f['helper_exit_code']==1 and f['helper_exited_and_reaped']and sha(log)==f['log_sha256']
 assert 'RESOURCE STOP'not in text and 'MONITOR ERROR'not in text
 rows=re.findall(r'^BUILD (\w+)\n(?:(?!^BUILD ).)*?^EXIT (-?\d+) ',text,re.M|re.S);assert[n for n,c in rows if c=='0']==f['passed_modules']
 if num>1:
  assert f['continuation_proposal_sha256']==sha(OldQ)and f['continuation_helper_sha256']==sha(OldH)
  for snapshot,h in f['source_snapshots'].items():assert sha(snapshot)==h
 for name in f['passed_modules']:
  assert name not in passed;passed[name]={'source_sha256':f['outputs'][name]['.v'],'object_sha256':f['outputs'][name]['.vo']}
 prior.append({'attempt':num,'receipt_sha256':sha(receipt),'log_sha256':sha(log),'passed_modules':f['passed_modules']})
assert passed==q['frozen_six_passed_pairs']and list(passed)==q['source_order'][:6]
scope={'re':re}
for node in tree.body:
 if isinstance(node,ast.FunctionDef)and node.name in['mask','skeleton']:exec(compile(ast.Module(body=[node],type_ignores=[]),'<proof-boundary-functions-only>','exec'),scope)
for name,row in q['sources'].items():
 current=Path(row['path']).read_text();assert sha(row['path'])==q['initial_repair_sources'][name]
 assert scope['skeleton'](current,len(row['planned_theorems']))==scope['skeleton'](row['source_text'],len(row['planned_theorems']))
 assert not re.search(r'\b(?:Axiom|Axioms|Admitted|admit|Admit|Parameter|Abort|Defined|Save)\b',scope['mask'](current))
 if name in passed:
  assert sha(row['path'])==passed[name]['source_sha256']
  for ext,key in[('.v','source_sha256'),('.vo','object_sha256')]:assert sha(N/'build'/(name+ext))==passed[name][key]
 else:assert not(N/'build'/(name+'.vo')).exists()
fifth=L/(S+'-attempt5-SourceParallelWorkerRecordAvailability.v');current=Path(q['sources'][q['only_remaining_modules'][0]]['path']).read_text()
old='   { change(option_map(fun out=>(out,SourceTypedRefProtocol.Silent))\n      (SourceInstallPublicationControl.take SourceParallelInstallBody.Packet actor cell)=Some(nextCell,SourceTypedRefProtocol.Silent)).\n     rewrite Take;reflexivity. }'
typed='@SourceTypedRefProtocol.Silent (SourceInstallRecordState.RecordState SourceParallelInstallBody.Packet) bool'
new='   { change(option_map(fun out=>(out,'+typed+'))\n      (SourceInstallPublicationControl.take SourceParallelInstallBody.Packet actor cell)=Some(nextCell,'+typed+')).\n     rewrite Take;reflexivity. }'
assert fifth.read_text().count(old)==1 and current==fifth.read_text().replace(old,new)
assert sha(q['first_repair_diff'])==q['first_repair_diff_sha256']=='602c09f8bc52d7542f5126a46a787c4b83c673a2db15b5728030e58c4be20b82'
C=R/q['prior_checkpoint'];assert sha(C)==q['prior_checkpoint_sha256']=='3a4fc36e6d7d9c6ca8f08adf9a8fc95060df5040152059c6b39628d75b5738f0';c=load(C);assert len(c['objects'])==c['module_count']==4432 and c['assumption_categories']=='all four empty'
for path,h in c['transcription_files'].items():assert sha(R/path)==h,path
for name,pair in c['objects'].items():
 assert sha(R/'rocq'/(name+'.v'))==pair['source_sha256']
 for ext,key in[('.v','source_sha256'),('.vo','object_sha256')]:assert sha(N/'build'/(name+ext))==pair[key]
prefix='/usr/lib/aarch64-linux-gnu/ocaml/5.4.1/coq/';assert len(c['installed_library_inventory'])==703
for path,h in c['installed_library_inventory'].items():assert path.startswith(prefix)and sha(N/'linux-coqlib'/path[len(prefix):])==h
assert sha(q['strict_builder'])==q['strict_builder_sha256']=='5d5f4fc2fa0cb9830101d0e866c76fe90a46bf6a2cc88de13fc1774aae88d5cb'
assert q['guards']==dict(per_compiler_seconds=300,compiler_rss_kib=12582912,system_memory_free_percentage_floor=20,actual_free_kib_admission_floor=None,OCAMLRUNPARAM='o=1')
for path,h in p['selected_compiler_runtime_sha256'].items():assert sha(path)==h
assert sha(p['native_provenance'])==p['native_provenance_sha256']and sha(p['python_executable']['path'])==p['python_executable']['sha256']
for key,value in p['inherited_relevant_variables_expected'].items():assert os.environ.get(key)==value,key
for num in range(6,10):
 for suffix in['.log','-checkpoint.json','-stdoutstderr.log']:assert not(L/(S+f'-firstcheck-attempt{num}'+suffix)).exists()
 for name in q['source_order']:assert not(L/(S+f'-attempt{num}-'+name+'.v')).exists()
parents={child:node for node in ast.walk(tree)for child in ast.iter_child_nodes(node)}
calls=[n for n in ast.walk(tree)if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='verify_retained'];assert len(calls)==2 and all(isinstance(parents[n],ast.Expr)for n in calls)
assert "receipt':str(receipt_path)"in t and 'for snapshot_path,h'in t
result={'status':'read_only_attempts6_through9_admission_passed_no_compiler','proposal_sha256':sha(Q),'helper_sha256':sha(H),'reviewer_sha256':sha(__file__),'exact_prior_runner_derivative':True,'prior_five_terminal_ordinary_failures':prior,'prior_4432_source_object_pairs_rechecked':True,'copied_library_objects':703,'six_passed_pairs_rechecked':passed,'only_remaining_modules':q['only_remaining_modules'],'initial_source_hashes':q['initial_repair_sources'],'proof_mask_matches_original_frozen_v5':True,'Silent_type_parameters_only_delta_since_attempt5':True,'four_additional_invocations_maximum':True,'attempts6_through9_paths_absent':True,'stop_after_success_or_resource_monitor_nonproof_failure':True,'passed_pairs_not_rebuilt':True,'guards':q['guards'],'direct_PID_monitor_unchanged':True,'no_compiler_process_FIFO_parent_Docker_Git_or_acceptance_action':True,'full_port_complete':False}
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({'report':str(out),'sha256':sha(out),'reviewer_sha256':sha(__file__)},indent=2))
