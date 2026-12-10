"""Pure candidate-prefix length counterexample; no actual provider paths are read."""
from pathlib import Path
import ast,builtins,collections,contextlib,copy,hashlib,io,json,os,re,socket,stat,subprocess
from unittest.mock import patch
ROOT=Path('/workspace/conleche-to-hol-rocq');E=ROOT/'verification/cloud/evidence';A=E/'native-explicit-e7-provider-plan-source-v1';HERE=E/'native-explicit-e7-provider-plan-independent-source-v1'
inputs={
 A/'provider_plan.py':'aa18cdf70b7beeccf10c6467346017c7d4a3362f2ca2eaecfbf234bd8cdecabe',
 A/'fixture_factory.py':'bab2dc49cb7d773c386b253625acabfb0168e909a373253eb9fd7b11ac60c3c8',
 A/'test_provider_plan.py':'ca51d5e551eef6b4788a639a59122896f3c94ae8b1a445bfe2a2b686b8183a50',
 E/'native-explicit-e7-source-design-v18/source-frontier.json':'2b31ef124e68e70ea64cac14eee3a1901af5e82f79ee82504141bf3c37ebf1e5'}
buffers={p:p.read_bytes()for p in inputs};assert all(hashlib.sha256(buffers[p]).hexdigest()==d for p,d in inputs.items())
h={'__name__':'retained_guard_only','__file__':str(A/'test_provider_plan.py')};exec(compile(buffers[A/'test_provider_plan.py'],'exact guard source','exec'),h)
with h['pure_only']():
 ns={};fs={};exec(compile(buffers[A/'provider_plan.py'],'exact validator source','exec'),ns);exec(compile(buffers[A/'fixture_factory.py'],'exact fixture factory','exec'),fs)
 frontier_raw=buffers[E/'native-explicit-e7-source-design-v18/source-frontier.json']
 plan,blobs=fs['make_fixture'](json.loads(frontier_raw),{'frontier':ns['FRONTIER_SHA256'],'root':ns['ROOT_DESIGN_SHA256'],'cache':ns['CACHE_CLARIFICATION_SHA256']})
 long_root='/'+'a'*4095
 plan['route']['orderedSearchPath'][1]=long_root
 lengths=[]
 for candidate in plan['packageCandidates']:
  package=candidate['package'][0];row=candidate['observations'][1]
  row['searchRoot']=long_root;row['packageDirectoryPath']=long_root+'/'+package;row['rootOleanPath']=long_root+'/'+package+'.olean'
  lengths.append({'package':package,'packageDirectoryPath_bytes':len(row['packageDirectoryPath'].encode()),'rootOleanPath_bytes':len(row['rootOleanPath'].encode())})
 try:
  accepted=ns['validate_plan'](frontier_raw,h['wire'](plan),blobs);refused=None
 except ns['PlanError']as error:accepted=None;refused=str(error)
 result={'schema':'e7_independent_candidate_prefix_path_bound_probe_v1','validator_sha256':inputs[A/'provider_plan.py'],
     'supplied_second_root_bytes':len(long_root.encode()),'documented_per_path_limit':4096,'derived_candidate_path_lengths':lengths,
     'candidate_prefix_paths_exceed_declared_schema_and_contract_limit':all(r['packageDirectoryPath_bytes']>4096 and r['rootOleanPath_bytes']>4096 for r in lengths),
     'validator_accepted':accepted is not None,'refusal':refused,'accepted_result':accepted,
     'synthetic_unselected_root_only':True,'guarded_operation_attempts':h['DENIED'],
     'actual_provider_access':False,'proof_acceptance':False,'full_port_complete':False}
with(HERE/'candidate-path-bound-probe-v1.json').open('x')as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'validator_accepted':accepted is not None,'candidate_paths_above4096':len(lengths)*2,'root_bytes':len(long_root),'actual_provider_access':False}))
