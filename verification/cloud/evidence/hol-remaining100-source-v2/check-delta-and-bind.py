"""Bounded source-only V1/V2 delta and final delivery binding."""
import ast,difflib,hashlib,json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[4];C=ROOT/'verification/cloud';HERE=Path(__file__).parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
freeze=json.loads((HERE/'freeze.json').read_text());tests=json.loads((HERE/'tests.json').read_text())
for name,digest in {**freeze['pins'],**freeze['unchanged_reused_sources'],**freeze['preserved_v1']}.items():assert sha(ROOT/name)==digest
assert tests['tests']==70 and tests['failures']==tests['errors']==0

def nodes(stem,version):
 t=ast.parse((C/(stem+'_v'+str(version)+'.py')).read_text());result={}
 for n in t.body:
  if isinstance(n,(ast.FunctionDef,ast.ClassDef)):result[n.name]=ast.dump(n,include_attributes=False)
 return result
old=nodes('hol_remaining100_snapshot',1);new=nodes('hol_remaining100_snapshot',2)
a=ast.parse((C/'hol_remaining100_snapshot_v1.py').read_text());b=ast.parse((C/'hol_remaining100_snapshot_v2.py').read_text())
a=next(n for n in a.body if isinstance(n,ast.ClassDef)and n.name=='Snapshot');b=next(n for n in b.body if isinstance(n,ast.ClassDef)and n.name=='Snapshot')
a={n.name:ast.dump(n,include_attributes=False)for n in a.body if isinstance(n,ast.FunctionDef)};b={n.name:ast.dump(n,include_attributes=False)for n in b.body if isinstance(n,ast.FunctionDef)}
assert set(a)==set(b)
unchanged_snapshot=[name for name in a if a[name]==b[name]]
assert set(a)-set(unchanged_snapshot)=={'json'}
assert all(old[n]==new[n]for n in ('absolute','identity'))
a=nodes('hol_remaining100_evidence',1);b=nodes('hol_remaining100_evidence',2)
resource_names=['natural','finite_seconds','memory_headroom','process_identity']
assert all(a[n]==b[n]for n in resource_names)
# Sample decoding is the only resource-observation algorithm change.
source=(C/'hol_remaining100_evidence_v1.py').read_text().replace('sample = json.loads(line)','sample = strict_json_loads(line)')
node=next(n for n in ast.parse(source).body if isinstance(n,ast.FunctionDef)and n.name=='verify_resource_evidence')
assert ast.dump(node,include_attributes=False)==b['verify_resource_evidence']
# Producer implementation is unchanged after known import/plan bindings.
x=(C/'rebuild_hol_remaining100_v1.py').read_text();y=(C/'rebuild_hol_remaining100_v2.py').read_text()
for stem in ('hol_remaining100_snapshot','hol_remaining100_evidence'):
 y=y.replace(stem+'_v2',stem+'_v1')
y=y.replace('remaining100-linux-plan-v2.json','remaining100-linux-plan-v1.json')
import re
y=re.sub(r"PLAN_SHA = '[0-9a-f]+'",re.search(r"PLAN_SHA = '[0-9a-f]+'",x).group(),y)
assert x==y
changed=['hol_remaining100_snapshot','hol_remaining100_evidence','rebuild_hol_remaining100','review_hol_remaining100','test_hol_remaining100']
for stem in changed:
 before=(C/(stem+'_v1.py')).read_text().splitlines(keepends=True);after=(C/(stem+'_v2.py')).read_text().splitlines(keepends=True)
 with (HERE/(stem+'.diff')).open('x')as f:f.writelines(difflib.unified_diff(before,after,fromfile=stem+'_v1.py',tofile=stem+'_v2.py'))
record={'schema':'hol_remaining100_source_delta_v2','snapshot_methods_bytecode_AST_unchanged':unchanged_snapshot,
 'snapshot_only_existing_method_changed':'json','new_pure_functions':['strict_json_loads','same_json'],
 'unchanged_resource_arithmetic_functions':resource_names,'resource_sample_algorithm_changes_only_JSON_decoder':True,
 'producer_identical_after_version_and_plan_hash_normalization':True,'contract_sources_ML_and106recipe_resources_unchanged':True,
 'source_only':True,'proof_acceptance':False,'full_port_complete':False}
with (HERE/'delta.json').open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
controls=['freeze.json','tests.json','tests.log','test-isolated-v2.py','preserved-v1-pins.json','prepare-v2.py','freeze-v2.py','check-delta-and-bind.py','delta.json']+[s+'.diff'for s in changed]
delivery={'schema':'hol_remaining100_source_delivery_v2','status':'frozen_v2_correction_with_isolated_checks_pending_independent_review',
 'source_pins':freeze['pins'],'unchanged_reused_sources':freeze['unchanged_reused_sources'],
 'evidence_pins':{str((HERE/name).relative_to(ROOT)):sha(HERE/name)for name in controls},
 'tests':70,'failures':0,'errors':0,'preserved_peer_fixture_files':1637,
 'new_build_dir':'/workspace/.proof-native/hol-linux-remaining100-v2','new_evidence_dir':'/workspace/.proof-native/hol-linux-remaining100-evidence-v2',
 'exact_sources':100,'exact_exports':516,'concrete_commands':106,'prospective_math_prefix_if_all_future_checks_pass':342,
 'actual_result_sha256':None,'actual_ledger_sha256':None,'ready':False,'authorized':False,'accepted':False,'full_port_complete':False,
 'actual_build_or_prefix_or_native_proof_evidence_read':False,'producer_proof_compiler_kernel_or_lock_job_executed':False,
 'required_next':'Independent V2 source/negative-fixture review, root approval of exact source/resource proposal, and separately scheduled actual proof slot.'}
with (HERE/'delivery.json').open('x')as f:json.dump(delivery,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'delivery_sha256':sha(HERE/'delivery.json'),'test_report_sha256':sha(HERE/'tests.json'),'delta_sha256':sha(HERE/'delta.json')}))
