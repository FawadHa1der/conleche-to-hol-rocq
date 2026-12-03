"""Read-only: exact attempts7-9 derivative, single approved type annotation, seven retained pairs."""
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
Q=L/(S+'-continuation-proposal-v3.json');assert sha(Q)=='58ffc74e497e7ed7a737454a79a2999e0e054e610fbdf4addeb1914fe08c0cc0';q=load(Q)
H=L/(S+'-continuation-v3.py');assert sha(H)=='884ee5fb9115750e44c4f3704616abe582fbbbf1652cb936552529216d8f812f';t=H.read_text();tree=ast.parse(t)
OldQ=Path(q['previous_v2_proposal']);OldH=Path(q['previous_v2_helper']);assert sha(OldQ)==q['previous_v2_proposal_sha256']=='5a3a34da5dc745308fb0e7cbffec25e42367a65937c7d01cb7a7704abba7a344';assert sha(OldH)==q['previous_v2_helper_sha256']=='cdb6b5126652c3d99acdadff8496f0660cda7e3024b4b4caf48217090088c113';oldq=load(OldQ)
expected=OldH.read_text().replace('-continuation-proposal-v2.json','-continuation-proposal-v3.json').replace(sha(OldQ),sha(Q))
expected=expected.replace("q['prior_attempts_already_consumed']==5 and q['additional_invocations_maximum']==4 and 6<=a.attempt<=9","q['prior_attempts_already_consumed']==6 and q['additional_invocations_maximum']==3 and 7<=a.attempt<=9")
expected=expected.replace("expected_proposal=q['prior_continuation_proposal_sha256'] if attempt<=5 else sha(Q)","expected_proposal=q['prior_continuation_proposal_sha256'] if attempt<=5 else q['previous_v2_proposal_sha256'] if attempt==6 else sha(Q)")
expected=expected.replace("expected_helper=q['prior_continuation_helper_sha256'] if attempt<=5 else sha(__file__)","expected_helper=q['prior_continuation_helper_sha256'] if attempt<=5 else q['previous_v2_helper_sha256'] if attempt==6 else sha(__file__)")
expected=expected.replace("q['frozen_six_passed_pairs']","q['frozen_seven_passed_pairs']").replace('if a.attempt==6:','if a.attempt==7:')
before=" text=Path(row['path']).read_text();assert skeleton(text,len(row['planned_theorems']))==skeleton(row['source_text'],len(row['planned_theorems'])),('outside proof edit',name)"
after=" text=Path(row['path']).read_text();baseline_text=row['source_text']\n annotation=q['approved_definition_annotation']\n if name==annotation['module']:\n  assert baseline_text.count(annotation['old'])==1\n  baseline_text=baseline_text.replace(annotation['old'],annotation['new'])\n assert skeleton(text,len(row['planned_theorems']))==skeleton(baseline_text,len(row['planned_theorems'])),('outside proof or approved annotation edit',name)"
assert expected.count(before)==1 and t==expected.replace(before,after)
changed={k for k in set(q)|set(oldq)if q.get(k)!=oldq.get(k)}
assert changed=={'status','prior_attempts_already_consumed','additional_invocations_maximum','execution_authority','initial_repair_sources','first_repair_diff','first_repair_diff_sha256','first_repair_scope','previous_v2_proposal','previous_v2_proposal_sha256','previous_v2_helper','previous_v2_helper_sha256','frozen_six_passed_pairs','frozen_seven_passed_pairs','only_remaining_modules','approved_definition_annotation','allowed_changes','stop_conditions','preserved_evidence'}
assert q['attempt_count_total_maximum']==9 and q['prior_attempts_already_consumed']==6 and q['additional_invocations_maximum']==3
assert q['only_remaining_modules']==['SourceParallelWorkerCounterAvailability']
for path,h in q['preserved_evidence'].items():assert sha(path)==h,path
for path,h in oldq['preserved_evidence'].items():assert q['preserved_evidence'][path]==h
P=Path(q['baseline_firstcheck_proposal']);assert sha(P)==q['baseline_firstcheck_proposal_sha256']=='4aa6ee91a7f042ffc4518970fc4dbe13b1ddc7da3c79294dbb39f6dfe60c86ad';p=load(P)
assert p['sources']==q['sources']and p['new_modules']==q['source_order']and p['guard_policy']==q['guards']
ann=q['approved_definition_annotation'];assert ann['module']==q['only_remaining_modules'][0]
assert ann['old']=='Definition busy table actor:=match table actor with'
assert ann['new']=='Definition busy(table:nat->option SourceParallelWorkerClaimMachine.Task)(actor:nat):=match table actor with'
assert sha(ann['review'])==ann['review_sha256']=='e1d1297593e44d04ea96224b25f79a0e53c657d0c1830b3781c0998fe585b1c9'
assert sha(q['first_repair_diff'])==q['first_repair_diff_sha256']=='e402ef1266a7c70c963d0c34564be33549773da729c1ebe5a0813f055f2dbb8c'
passed={};prior=[]
for num in range(1,7):
 receipt=L/(S+f'-firstcheck-attempt{num}-checkpoint.json');f=load(receipt);log=L/(S+f'-firstcheck-attempt{num}.log');text=log.read_text()
 assert f['helper_exit_code']==1 and f['helper_exited_and_reaped']and sha(log)==f['log_sha256']
 assert 'RESOURCE STOP'not in text and 'MONITOR ERROR'not in text
 rows=re.findall(r'^BUILD (\w+)\n(?:(?!^BUILD ).)*?^EXIT (-?\d+) ',text,re.M|re.S);assert[n for n,c in rows if c=='0']==f['passed_modules']
 if num>1:
  assert f['continuation_proposal_sha256']==(q['prior_continuation_proposal_sha256']if num<=5 else sha(OldQ))
  assert f['continuation_helper_sha256']==(q['prior_continuation_helper_sha256']if num<=5 else sha(OldH))
  for snapshot,h in f['source_snapshots'].items():assert sha(snapshot)==h
 for name in f['passed_modules']:
  assert name not in passed;passed[name]={'source_sha256':f['outputs'][name]['.v'],'object_sha256':f['outputs'][name]['.vo']}
 prior.append({'attempt':num,'receipt_sha256':sha(receipt),'log_sha256':sha(log),'passed_modules':f['passed_modules']})
assert passed==q['frozen_seven_passed_pairs']and list(passed)==q['source_order'][:7]
scope={'re':re}
for node in tree.body:
 if isinstance(node,ast.FunctionDef)and node.name in['mask','skeleton']:exec(compile(ast.Module(body=[node],type_ignores=[]),'<proof-boundary-functions-only>','exec'),scope)
for name,row in q['sources'].items():
 current=Path(row['path']).read_text();assert sha(row['path'])==q['initial_repair_sources'][name]
 baseline=row['source_text']
 if name==ann['module']:
  assert baseline.count(ann['old'])==1;baseline=baseline.replace(ann['old'],ann['new'])
  assert current==baseline and sha(row['path'])==ann['candidate_sha256']=='7e886783a03c18aef78d5d7992bf063556eedea1d902cd2a148c101978509d82'
 assert scope['skeleton'](current,len(row['planned_theorems']))==scope['skeleton'](baseline,len(row['planned_theorems']))
 assert not re.search(r'\b(?:Axiom|Axioms|Admitted|admit|Admit|Parameter|Abort|Defined|Save)\b',scope['mask'](current))
 if name in passed:
  assert sha(row['path'])==passed[name]['source_sha256']
  for ext,key in[('.v','source_sha256'),('.vo','object_sha256')]:assert sha(N/'build'/(name+ext))==passed[name][key]
 else:assert not(N/'build'/(name+'.vo')).exists()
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
for num in range(7,10):
 for suffix in['.log','-checkpoint.json','-stdoutstderr.log']:assert not(L/(S+f'-firstcheck-attempt{num}'+suffix)).exists()
 for name in q['source_order']:assert not(L/(S+f'-attempt{num}-'+name+'.v')).exists()
result={'status':'read_only_attempts7_through9_single_annotation_admission_passed_no_compiler','proposal_sha256':sha(Q),'helper_sha256':sha(H),'reviewer_sha256':sha(__file__),'full_helper_derivative_exact':True,'six_terminal_attempts_preserved':prior,'seven_passed_pairs_rechecked':passed,'prior_4432_pairs_and_703_libraries_rechecked':True,'approved_nonproof_annotation':ann,'all_other_nonproof_bytes_frozen':True,'remaining_modules':q['only_remaining_modules'],'max_further_invocations':3,'attempt7_to9_outputs_absent':True,'strict_driver_and_runtime_guard_code_unchanged':True,'guards':q['guards'],'no_compiler_FIFO_parent_Docker_Git_or_shared_acceptance_action':True,'full_port_complete':False}
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({'report':str(out),'sha256':sha(out),'reviewer_sha256':sha(__file__)},indent=2))
