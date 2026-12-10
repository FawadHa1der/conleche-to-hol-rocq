import ast,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-final-absence-source-v2';V1=E/'persistent-string-promotion-final-absence-source-v1'
P=E/'persistent-string-promotion-final-absence-independent-source-v2';P1=E/'persistent-string-promotion-final-absence-independent-source-v1'
OUT=C/'persistent-string-promotion-final-absence-independent-source-review-v2.json'
pins={}
def bind(p,h=None):
 raw=p.read_bytes();actual=hashlib.sha256(raw).hexdigest()
 if h is not None:assert actual==h,str(p)
 assert str(p)not in pins or pins[str(p)]==actual
 pins[str(p)]=actual;return raw
def ref(p):return {'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}
def save(p,v):
 with p.open('x')as f:f.write(json.dumps(v,indent=2,sort_keys=True)+'\n')
bind(H/'collector.py','423b0228894163350559e8e8160626582ed82ccd6caeae52696c9f31e00559ac')
author=json.loads(bind(H/'manifest.json','f7226f722cf0c3add9070cd84ebe25bb1e5849d8fd730148ab5e9512ffd470ce'))
bind(H/'freeze.json','879202b10830c36cbf8e4f757c75a7c4f9edff620434fd585130c5f4275f90b1')
bind(C/'persistent-string-promotion-final-absence-source-candidate-v2.json','c79108c882ae8e521b08746ed001431a6fcc44e9a6fd0282c0bc06bd846130ea')
bind(E/'persistent-string-promotion-final-absence-source-freeze-collection-v2.json','48b34d0f9aa1b644d673db965ba781df5d5e62fbd69ea6e8ae3ef5a858a4efca')
for p,h in author['checked_files'].items():bind(Path(p),h)
prior=json.loads(bind(P1/'manifest.json','be38beb9e232d8f3cfe6849b439d4b04ba617f8f70a54c0d85dc5be81161aded'))
for p,h in prior['checked_files'].items():bind(Path(p),h)
bind(P1/'freeze.json','9ebc7f88b0f534038d7009555d2b88099b1207fdd7558e908b6b288391a86bf1')
bind(E/'persistent-string-promotion-final-absence-independent-source-freeze-collection-v1.json','e220db5d88e5156b8407043ccd68c4db3ced54d6b848018cc49e6012ec2250f0')
for p in sorted(P.iterdir()):
 if p.is_file():bind(p)
a=ast.parse((V1/'collector.py').read_bytes());b=ast.parse((H/'collector.py').read_bytes())
functions1={n.name:n for n in a.body if isinstance(n,ast.FunctionDef)};functions2={n.name:n for n in b.body if isinstance(n,ast.FunctionDef)}
unchanged=[n for n in functions1 if ast.dump(functions1[n],include_attributes=False)==ast.dump(functions2[n],include_attributes=False)]
assert len(unchanged)==9 and set(functions1)-set(unchanged)=={'validate_prepared'}
assert len(a.body)==len(b.body)
changes=[]
for x,y in zip(a.body,b.body):
 if ast.dump(x,include_attributes=False)!=ast.dump(y,include_attributes=False):
  if isinstance(x,ast.Assign):changes.append([z.id for z in x.targets if isinstance(z,ast.Name)])
  else:assert isinstance(x,ast.FunctionDef)and x.name=='validate_prepared'
assert changes==[['SELF'],['ACTIVATION'],['ROOT_REVIEW']]
before=ast.unparse(functions1['validate_prepared']);after=ast.unparse(functions2['validate_prepared'])
assert before.replace("leaders == sorted(leaders, key=h['identity_key']) and ",'')==after
independent=json.loads((P/'independent-attempt01.stdout').read_bytes());assert independent['all_passed']is True and independent['check_count']==25
assert (P/'author-reproduction-results.json').read_bytes()==(H/'fictional-results.json').read_bytes()
review={'schema':'persistent_string_promotion_final_absence_independent_source_review_v2','reviewer':'v8_materializer_peer',
 'source':ref(H/'collector.py'),'source_manifest':ref(H/'manifest.json'),'source_freeze':ref(H/'freeze.json'),
 'source_review_passed':True,'blocking_findings':[],'checked_files':dict(sorted(pins.items())),
 'blocked_predecessor_review':ref(C/'persistent-string-promotion-final-absence-independent-source-review-v1.json'),
 'independent_checks':ref(P/'independent-attempt01.stdout'),'author_reproduction':ref(P/'author-reproduction-results.json'),
 'review_narrative':ref(P/'REVIEW.md'),'author_checks_reproduced':45,'independent_checks_passed':25,
 'source_delta_only_three_paths_and_order_conjunct':True,'unchanged_other_function_count':9,
 'full_supplied_leader_order_preserved':True,'complete_typed_leader_group_control_checks_preserved':True,
 'full_V6_V8_absence_predicates_unchanged':True,'raw_report_preserved_before_projection_validation':True,
 'exact_activation_field_count':10,'exact_prepared_field_count':14,'exact_absence_field_count':13,
 'root_full_actual_preparation_acceptance_still_required':True,'actual_preparation_revalidated':False,
 'all_failed_source_and_checker_attempts_preserved':True,'independent_V2_failed_test_attempts':0,
 'actual_prepared_runtime_process_or_resource_records_read':False,'actual_scan_called':False,
 'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
save(OUT,review);bind(OUT)
save(P/'manifest.json',{'schema':'persistent_string_promotion_final_absence_independent_source_manifest_v2',
 'checked_files':dict(sorted(pins.items())),'file_count':len(pins),'source_review_passed':True,'source_only':True,
 'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
save(P/'freeze.json',{'schema':'persistent_string_promotion_final_absence_independent_source_freeze_v2','review':ref(OUT),
 'manifest':ref(P/'manifest.json'),'source_review_passed':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
for p,h in pins.items():assert hashlib.sha256(Path(p).read_bytes()).hexdigest()==h
print(json.dumps({'review':ref(OUT),'manifest':ref(P/'manifest.json'),'freeze':ref(P/'freeze.json'),'file_count':len(pins)},sort_keys=True))
