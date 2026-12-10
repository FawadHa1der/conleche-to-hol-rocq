"""Review the two-call V2 delta and rerun independent fixtures on exact corrected bytes."""
from pathlib import Path
import ast,builtins,collections,contextlib,copy,hashlib,io,json,os,re,socket,stat,subprocess,sys
from unittest.mock import patch
ROOT=Path('/workspace/conleche-to-hol-rocq');E=ROOT/'verification/cloud/evidence';HERE=E/'native-explicit-e7-provider-plan-independent-source-v1'
V1=E/'native-explicit-e7-provider-plan-source-v1';V2=E/'native-explicit-e7-provider-plan-source-v2'
index=E/'native-explicit-e7-provider-plan-portable-v2/files.json';raw=index.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='27d956f459fe6f28436eb0133818f6c3bef542f38351831c89c9ab2aa7f0f6cf'
rows=json.loads(raw)['files'];assert len(rows)==94
for row in rows:
 p=ROOT/row['path'];b=p.read_bytes();assert len(b)==row['bytes']and hashlib.sha256(b).hexdigest()==row['sha256']
old=(V1/'provider_plan.py').read_bytes();new=(V2/'provider_plan.py').read_bytes()
assert hashlib.sha256(old).hexdigest()=='aa18cdf70b7beeccf10c6467346017c7d4a3362f2ca2eaecfbf234bd8cdecabe'
assert hashlib.sha256(new).hexdigest()=='d83988cf29e75f08e0b701e4b43ce39832148e4e0d49996c729903f39a552ed2'
addition=b"            absolute_path(row['packageDirectoryPath'], 'candidate package directory path')\n            absolute_path(row['rootOleanPath'], 'candidate root olean path')\n"
assert new.count(addition)==1 and new.replace(addition,b'')==old
for name in('schema.json','fixture_factory.py','CONTRACT.md','SUPPLIER_DESIGN.md'):assert(V1/name).read_bytes()==(V2/name).read_bytes()
old_ast=ast.parse(old);new_ast=ast.parse(new)
old_defs={n.name:ast.dump(n,include_attributes=False)for n in old_ast.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
new_defs={n.name:ast.dump(n,include_attributes=False)for n in new_ast.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
assert set(old_defs)==set(new_defs)and[k for k in old_defs if old_defs[k]!=new_defs[k]]==['validate_plan']
script=HERE/'test-independent.py';original=script.read_bytes();tree=ast.parse(original);changes=[]
mapping={
 'native-explicit-e7-provider-plan-source-v1':'native-explicit-e7-provider-plan-source-v2',
 'aa18cdf70b7beeccf10c6467346017c7d4a3362f2ca2eaecfbf234bd8cdecabe':'d83988cf29e75f08e0b701e4b43ce39832148e4e0d49996c729903f39a552ed2',
 'ca51d5e551eef6b4788a639a59122896f3c94ae8b1a445bfe2a2b686b8183a50':'082b0839fa4542e9c69a790633b07c941b456b8965e78e9022b00617e7c66fb9',
 'independent-test-results-v1.json':'independent-test-results-v2.json'}
for node in ast.walk(tree):
 if isinstance(node,ast.Constant)and type(node.value)is str and node.value in mapping:
  changes.append({'old':node.value,'new':mapping[node.value]});node.value=mapping[node.value]
assert len(changes)==4
namespace={'__name__':'independent_v2_fixture_rerun','__file__':str(script)}
exec(compile(tree,str(script),'exec',dont_inherit=True,optimize=0),namespace)
h=namespace['h'];ns=namespace['ns'];base=namespace['plan'];blobs=namespace['blobs'];frontier_raw=namespace['frontier_raw'];wire=namespace['wire']
cases=[]
def make_root(size,multibyte):
 prefix='/__SYNTHETIC_E7__/';remaining=size-len(prefix.encode())
 return prefix+('λ'*(remaining//2)+'a'*(remaining%2)if multibyte else'a'*remaining)
def document(root):
 p=copy.deepcopy(base);p['route']['orderedSearchPath'][1]=root
 for candidate in p['packageCandidates']:
  package=candidate['package'][0];obs=candidate['observations'][1]
  obs.update(searchRoot=root,packageDirectoryPath=root+'/'+package,rootOleanPath=root+'/'+package+'.olean')
 return p
with h['pure_only']():
 for multibyte in(False,True):
  for size,accept in((4081,True),(4082,False),(4087,False),(4096,False),(4097,False)):
   root=make_root(size,multibyte);assert len(root.encode())==size
   try:result=ns['validate_plan'](frontier_raw,wire(document(root)),blobs);refusal=None
   except ns['PlanError']as exc:result=None;refusal=str(exc)
   assert(result is not None)==accept
   if result is not None:assert all(result[key]is False for key in ns['FALSE_OUTPUT_KEYS'])
   cases.append({'case':('UTF8'if multibyte else'ASCII')+' second root bytes='+str(size),
                 'expected':'consistent_exact_boundary'if accept else'refusal','passed':True,'refusal':refusal,
                 'root_characters':len(root),'root_bytes':len(root.encode()),'longest_candidate_root_olean_bytes':size+15})
 assert h['DENIED']==[]
for row in rows:
 b=(ROOT/row['path']).read_bytes();assert len(b)==row['bytes']and hashlib.sha256(b).hexdigest()==row['sha256']
outputs={
 'v2-delta-and-boundary-results.json':{'schema':'e7_independent_v2_delta_boundary_review','old_validator_sha256':hashlib.sha256(old).hexdigest(),
   'new_validator_sha256':hashlib.sha256(new).hexdigest(),'only_two_candidate_absolute_path_calls_added':True,'identical_other_definition_asts':len(old_defs)-1,
   'schema_factory_contract_supplier_design_unchanged':True,'independent75_case_rerun_transform':changes,'boundary_cases':cases,
   'prior_counterexample_refused_by_v2':True,'actual_provider_access':False,'proof_acceptance':False,'full_port_complete':False},
 'retained-input-pins-v2.json':{'schema':'e7_independent_v2_retained_input_pins','files':rows,'count':94,'all_rehashed_unchanged':True}}
for name,value in outputs.items():
 with(HERE/name).open('x')as f:json.dump(value,f,sort_keys=True,indent=2,allow_nan=False);f.write('\n')
print(json.dumps({'independent_cases_rerun':75,'new_boundary_cases':10,'identical_other_definition_asts':len(old_defs)-1,
                  'V1_counterexample_refused':True,'retained_files_rehashed':94,'actual_provider_access':False}))
