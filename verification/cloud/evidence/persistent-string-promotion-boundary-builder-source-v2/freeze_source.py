"""Freeze this source packet and its preserved attempts, never actual bindings."""
import hashlib,json,sys
from pathlib import Path

HERE=Path(__file__).resolve().parent
def sha(raw):return hashlib.sha256(raw).hexdigest()
def encode(value):return (json.dumps(value,indent=2,sort_keys=True)+'\n').encode()
def write(path,value):
 raw=encode(value)
 with path.open('xb')as stream:stream.write(raw)
 return {'path':str(path),'sha256':sha(raw),'bytes':len(raw)}
source=(HERE/'materialize_boundary.py').read_bytes()
if len(sys.argv)!=2 or sha(source)!=sys.argv[1]:raise SystemExit('exact final source SHA required')
scope={'__name__':'_source_packet_freeze'};exec(compile(source,str(HERE/'materialize_boundary.py'),'exec'),scope)
for path,digest in scope['SOURCES'].values():
 if sha(Path(path).read_bytes())!=digest:raise SystemExit('source dependency changed: '+path)
checks=json.loads((HERE/'attempt01/source-checks.json').read_bytes())
assert checks['all_passed']is True and checks['input_pins']['materialize_boundary.py']==sha(source)
count=sum(r['check_count']for r in checks['results']);assert count==217
prior=json.loads((HERE/'predecessor-source.json').read_bytes())
for value in prior['immutable_predecessor'].values():
 raw=Path(value['path']).read_bytes();assert sha(raw)==value['sha256']and len(raw)==value['bytes']
binding=json.loads((HERE/'boundary-bindings.inert.json').read_bytes())
issuance=json.loads((HERE/'root-issuance.inert.json').read_bytes())
assert binding['input_refs']=={} and binding['post_disposition_jobs']==[] and all(v is None for v in binding['auditor_bundle'].values())
assert all(binding[k]is None for k in ('recorded_utc','archive_representation','preservation_manifest','verification_result','parts_manifest','preservation_session','verification_session'))
assert all(issuance[k]is None for k in ('issued_utc','fresh_root_absence','independent_boundary_review'))
assert all(v[k]is False for v in (binding,issuance)for k in ('proof_acceptance','full_port_complete'))
files={}
for path in sorted(HERE.rglob('*')):
 if path.is_file():
  assert path not in (HERE/'manifest.json',HERE/'freeze.json'),'packet already frozen'
  raw=path.read_bytes();files[str(path.relative_to(HERE))]={'sha256':sha(raw),'bytes':len(raw)}
manifest=write(HERE/'manifest.json',{'schema':'persistent_string_promotion_boundary_builder_source_manifest_v2',
 'source':{'path':str(HERE/'materialize_boundary.py'),'sha256':sha(source)},'files':files,
 'source_dependencies':{p:h for p,h in scope['SOURCES'].values()},'historical_attempts_preserved':True,
 'source_only':True,'actual_boundary_validated':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze=write(HERE/'freeze.json',{'schema':'persistent_string_promotion_boundary_builder_source_freeze_v2',
 'manifest':manifest,'source_sha256':sha(source),'component_check_count':count,'actual_templates_inert':True,
 'source_review_authority_granted':False,'actual_guard_invoked':False,'actual_boundary_validated':False,
 'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
candidate=write(HERE.parent.parent/'persistent-string-promotion-boundary-builder-source-candidate-v2.json',{
 'schema':'persistent_string_promotion_boundary_builder_source_candidate_v2','source':{'path':str(HERE/'materialize_boundary.py'),'sha256':sha(source)},
 'manifest':manifest,'freeze':freeze,'contract':{'path':str(HERE/'BOUNDARY_DESIGN.md'),'sha256':files['BOUNDARY_DESIGN.md']['sha256']},
 'boundary_bindings':{'path':str(HERE/'boundary-bindings.inert.json'),'sha256':files['boundary-bindings.inert.json']['sha256']},
 'root_issuance':{'path':str(HERE/'root-issuance.inert.json'),'sha256':files['root-issuance.inert.json']['sha256']},
 'actual_boundary_bindings':None,'actual_gate':None,'actual_guard_result':None,'actual_dispatch':None,
 'ready':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':manifest,'freeze':freeze,'candidate':candidate,'source_files':len(files),
 'actual_boundary_validated':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
