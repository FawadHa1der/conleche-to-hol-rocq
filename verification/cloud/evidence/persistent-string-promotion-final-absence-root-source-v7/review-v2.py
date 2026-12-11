"""Root source review for absence collector V7; no collector execution."""
import ast,datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
A=E/'persistent-string-promotion-final-absence-source-v7';P=E/'persistent-string-promotion-final-absence-v7-independent-hol-peer-v1'
checked={}
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C) and not p.is_symlink();b=p.read_bytes();assert len(b)<=16*2**20
 actual=hashlib.sha256(b).hexdigest();assert h is None or actual==h,(str(p),actual,h)
 assert str(p)not in checked or checked[str(p)]==actual;checked[str(p)]=actual;return b
def doc(p,h=None):return json.loads(read(p,h))
def defs(s):return {n.name:n for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)}
def assigns(s):return {n.targets[0].id:n for n in ast.parse(s).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
peer=doc(P/'review.json','4046636f0723db757ef8c3a563ca19d17a363111548203747790519faa7ba275')
assert peer['source_review_passed']is True and peer['blocking_findings']==[] and peer['check_count']==24
assert all(peer[k]is False for k in ('process_scan_performed','actual_preparation_performed','archive_or_native_payload_read','collector_loader_or_main_executed','execution_authorization','proof_acceptance','full_port_complete'))
for f,h,key in [(A/'manifest.json','a657ec62fa7250a3200b0ebba1e53da28693040727e0ca265d260dde7349bd08','files'),(A/'freeze.json','18d5e302a837173219618b2f3b57428ff947b84d7e1cb5c5296584a3f27f2b66',None),(P/'manifest.json','e160f057fd2d4ffa1cf0162aaea9efd8feb2076f098a5e9d9c5f162312a9dd57','files'),(P/'freeze.json','8ada9bb30b1f112fbcadcb60a5c0faee2ecb329608ee924d815fff6e37556653',None)]:
 d=doc(f,h)
 if key:
  for q,sha in d[key].items():read(q,sha)
for q,sha in peer['checked_files'].items():read(q,sha)
old=read(E/'persistent-string-promotion-final-absence-source-v6/collector.py','39ac29853c0eb91635a20469e5d3fb5fa03f35917bd2eb037ab5ae770c5a8266').decode()
new=read(A/'collector.py','4a0eac1e2c6fd5dac4d99bbe8aa7527a715613040bc60fc6a21f3d93485520c6').decode()
od,nd=defs(old),defs(new);assert set(od)==set(nd)
assert {k for k in od if ast.get_source_segment(old,od[k])!=ast.get_source_segment(new,nd[k])}=={'validate_prepared'}
oldfn=ast.get_source_segment(old,od['validate_prepared']);newfn=ast.get_source_segment(new,nd['validate_prepared'])
replacements={
'persistent_string_promotion_v8_boundary_preparation_v1':'persistent_string_promotion_v13_boundary_preparation_v1',
'[20696,35992,42707,46293,46479,64642,70628,72360,73700,87689]':'[20696,35992,42707,46293,46479,48634,64642,70628,72360,73700,87576,87689]',
'len(leaders)==585':'len(leaders)==704','len(pids)==59':'len(pids)==68'}
for a,b in replacements.items():assert oldfn.count(a)==1;oldfn=oldfn.replace(a,b)
assert oldfn==newfn
oa,na=assigns(old),assigns(new);changed={k for k in oa if ast.dump(oa[k])!=ast.dump(na[k])}
assert set(oa)==set(na) and changed=={'SELF','OUT','ACTIVATION','ROOT_REVIEW','PREPARED','HISTORY','PREPARATION_FIELDS'}
assert ast.literal_eval(na['PREPARATION_FIELDS'].value)==ast.literal_eval(oa['PREPARATION_FIELDS'].value).replace('archive_representation','archive_representation historical_representation')
assert new.count('historical_representation')==1
for key in set(oa)-changed:assert ast.get_source_segment(old,oa[key])==ast.get_source_segment(new,na[key])
history=peer['retained_history'];assert (history['job_count'],history['null_session_count'],history['leader_count'],history['control_pid_count'])==(13,1,704,68)
assert peer['source_conservation']['other_definition_count_byte_identical']==9
scope=peer['historical_representation_scope']
assert scope['opaque_JSON_value']is True and scope['authenticated_only_as_part_of_root_accepted_whole_prepared_result']is True
assert scope['used_for_leader_control_or_absence_authority']is scope['used_for_accounting_origin_or_resource_authority']is scope['census_derived_from_summary_claims']is False
read(Path(__file__).parent/'review.py');read(Path(__file__).parent/'attempt01-tool-return.json');read(Path(__file__))
record={'schema':'persistent_string_promotion_final_absence_root_source_review_v7','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_review_passed':True,'blocking_findings':[],'checked_files':checked,'source':{'path':str(A/'collector.py'),'sha256':checked[str(A/'collector.py')]},'independent_source_review':{'path':str(P/'review.json'),'sha256':checked[str(P/'review.json')]},'changed_assignments':sorted(changed),'changed_existing_definitions':['validate_prepared'],'only_four_schema_and_history_literals_changed':True,'other_existing_definitions_unchanged':9,'root_accepted_preparation_SHA_binding_preserved':True,'historical_summary_is_opaque_and_has_no_absence_or_budget_authority':True,'complete_preparation_summary_validation_required_before_activation':True,'actual_process_scan_performed':False,'actual_gate_issued':False,'compiler_launch_authorized':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=C/'persistent-string-promotion-final-absence-root-source-review-v7.json'
with p.open('x')as f:json.dump(record,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'root_source_review':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'checked_files':len(checked),'actual_process_scan_performed':False,'full_port_complete':False},sort_keys=True))
