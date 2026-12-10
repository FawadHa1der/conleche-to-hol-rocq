"""Seal the bounded source-only driver packet; never open actual preparation/scan/capsule records."""
from pathlib import Path
import ast,hashlib,json
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-final-boundary-review-source-v2';Q=E/'persistent-string-promotion-final-boundary-review-v2-protocol-peer-v1'
SOURCE_SHA='af9593df5b1547000274bf5c8b481048f6bb320c33153d78691761b616ee3f1b'
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p):return Path(p).read_bytes()
def doc(p):return json.loads(read(p))
def ref(p):return {'path':str(p),'sha256':sha(read(p))}
def save(p,value):
 b=(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
 with Path(p).open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':sha(b)}
raw=read(H/'review.py');assert sha(raw)==SOURCE_SHA;n={'__name__':'_source_freeze','__file__':str(H/'review.py')};exec(compile(raw,str(H/'review.py'),'exec'),n)
contract=doc(H/'CONTRACT.json');writer=doc(H/'writer-closure-requirements.json')
external={str(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v1.json'):'dc76e7eabb2e5d3db4bfa6b3785992f388366ebdb96f297dd9fbfb4031a53e80',str(C/'persistent-string-promotion-boundary-preparation-failure-root-disposition-v1.json'):'bfedf2af899c9d79dc4b191d7ef55a047ada027b71b98bf22caa7702b39130b4'}
pins={}
def add(path,digest):
 path=str(path);assert path not in external,'actual historical control must remain unopened: '+path
 assert path not in pins or pins[path]==digest,path
 assert sha(read(path))==digest,path;pins[path]=digest
def add_map(values):
 for p,value in values.items():
  if type(value)is str:add(p,value)
  else:
   assert type(value)is dict and set(value)=={'bytes','sha256'}and type(value['bytes'])is int and len(read(p))==value['bytes'];add(p,value['sha256'])
for p,d in n['SOURCES'].values():add(p,d)
add_map(n['BOOTSTRAP_SOURCES']);add_map(contract['source_control_pins_rehashed_without_reference_map_dereference']);add_map(writer['fixed_source_control_pins'])
w=writer['required_writer_root_source_review'];assert w=={'path':str(C/'persistent-string-promotion-gate-materialization-root-source-review-v1.json'),'sha256':'d0f572f4c52d6a9e52a7a7ec79ee8bcfb2c81725ed55dadd5aaa758152c5e89f'};add(w['path'],w['sha256'])
assert len(writer['required_writer_root_checked_files'])==105
for p,d in writer['required_writer_root_checked_files'].items():
 if p in external:assert d==external[p]
 else:add(p,d)
for p,d in [(Q/'review.json','a0b5b5ef49b102f500a3457f2e91be4ba036b5740f953eb4bd9c7a8e2adbba90'),(Q/'manifest.json','66ba709f595377a8cd134959baad60502963cceb9343a89b181c57ee76902569'),(Q/'freeze.json','86b3c0283d3ffe27c7c2bd202f756e5ef221f55b144e4b054a13a30f22a3efed'),(E/'persistent-string-promotion-final-boundary-review-v2-protocol-peer-freeze-collection-v1.json','9a3f848296d1ebe64f0b42dbed8e8c65d37b5317671ddd379a4faebdd423e24b')]:add(p,d)
peer_manifest=doc(Q/'manifest.json');assert len(peer_manifest['files'])==7 and len(peer_manifest['source_pins'])==8;add_map(peer_manifest['files']);add_map(peer_manifest['source_pins'])
for p in sorted(H.rglob('*')):
 if p.is_file():add(p,sha(read(p)))
assert sha(read(E/'persistent-string-promotion-final-boundary-review-source-v1/review.py'))=='fac18ee73d7711b84372115fd5edb3e1fd3822cddc28488990eaa5ddb680ec8e'
assert doc(H/'fixture-results.json')['passed']==57 and doc(H/'lifecycle-results.json')['passed']==15
for a,b in [('fixture-results.json','fixture-results-reproduction.json'),('lifecycle-results.json','lifecycle-results-reproduction.json')]:assert read(H/a)==read(H/b)
command=doc(H/'command-template.json');assert len(command['argv'])==9 and command['argv'][5:]==[str(H/'review.py'),SOURCE_SHA,SOURCE_SHA,None]and command['execution_authorization']is False
capsule=doc(H/'capsule-template.json');assert set(capsule)==set(n['CAPSULE_FIELDS'].split())and len(capsule)==20
for k in ('all_relevant_controls_listed','no_intervening_command_jobs','actual_review_authorized','proof_acceptance','full_port_complete'):assert capsule[k]is False
assert capsule['input_refs']=={}and capsule['recorded_utc']is None
terminal=doc(H/'terminal-collection-contract.json');assert len(terminal['successful_outcome_fields'])==19 and len(terminal['collection_fields'])==11 and len(terminal['successful_file_keys'])==4
manifest={'schema':'persistent_string_promotion_final_boundary_review_source_manifest_v2','source':ref(H/'review.py'),'checked_files':pins,'checked_file_count':len(pins),
 'independent_source_review':ref(Q/'review.json'),'author_source_cases':72,'independent_source_cases':125,'writer_root_context_entry_count':105,'writer_root_context_source_entries_rehashed':104,
 'external_historical_controls_not_opened':external,'writer_root_context_required_in_driver_root_checked_map':writer['required_writer_root_checked_files'],
 'actual_acceptance_hash_remains_capsule_bound':True,'source_only':True,'actual_records_read':False,'actual_boundary_validated':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
mr=save(H/'manifest.json',manifest)
fr=save(H/'freeze.json',{'schema':'persistent_string_promotion_final_boundary_review_source_freeze_v2','manifest':mr,'source':ref(H/'review.py'),'independent_source_review':ref(Q/'review.json'),'templates_inert':True,'source_only':True,'actual_records_read':False,'actual_boundary_validated':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
candidate={'schema':'persistent_string_promotion_final_boundary_review_source_candidate_v2','source':ref(H/'review.py'),'manifest':mr,'freeze':fr,'contract':ref(H/'CONTRACT.json'),'command_template':ref(H/'command-template.json'),'capsule_template':ref(H/'capsule-template.json'),'terminal_contract':ref(H/'terminal-collection-contract.json'),'writer_closure_requirements':ref(H/'writer-closure-requirements.json'),'independent_source_review':ref(Q/'review.json'),'root_source_review':None,'actual_capsule':None,'actual_tool_terminal_collection':None,'actual_independent_boundary_review':None,'ready':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
cr=save(C/'persistent-string-promotion-final-boundary-review-source-candidate-v2.json',candidate)
for p,d in pins.items():assert sha(read(p))==d,p
print(json.dumps({'candidate':cr,'manifest':mr,'freeze':fr,'source':ref(H/'review.py'),'contract':ref(H/'CONTRACT.json'),'command_template':ref(H/'command-template.json'),'terminal_contract':ref(H/'terminal-collection-contract.json'),'checked_file_count':len(pins),'source_only':True,'actual_records_read':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
