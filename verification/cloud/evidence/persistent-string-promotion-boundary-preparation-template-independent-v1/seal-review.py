import datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-boundary-preparation-template-correction-v4';P=E/'persistent-string-promotion-boundary-preparation-template-independent-v1';checked={}
def raw(p,h=None):
 b=p.read_bytes();d=hashlib.sha256(b).hexdigest()
 if h is not None:assert d==h,str(p)
 assert str(p)not in checked or checked[str(p)]==d
 checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(raw(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def save(p,v):
 b=(json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
cp=C/'persistent-string-promotion-boundary-preparation-template-correction-v4.json'
candidate=doc(cp,'7e6b14fb9cb22836a6d931fb8f945091673e722a54bcedca0e970198f0513aa8')
manifest=doc(H/'manifest.json','31c8eccd15809240aae2a56f30191c43503f301e5e4b672cab6fd400ad1ac08b')
doc(H/'freeze.json','e6b7da610dc0ece4cebe0c0a227328162826a342c704931bf3b08208e2af6496')
assert len(manifest['checked_files'])==15
for p,h in manifest['checked_files'].items():assert p.startswith(str(C)+'/');raw(Path(p),h)
correction=doc(H/'correction.json','bbed201768ff02f95161883f829701b14a82c9322be0893f3f6da33437e77aa4')
assert correction['old_packet_usable_for_dispatch']is False and correction['old_packet_and_source_preserved']is True
rejection_path=C/'persistent-string-promotion-boundary-preparation-independent-source-rejection-v4.json'
rejection=doc(rejection_path,'1c851a54a93e8bc30544c624a71a6361151cde6185806a5d6779e17a3fa84f85')
previous_path=C/'persistent-string-promotion-boundary-preparation-independent-source-review-v4.json'
doc(previous_path,'1b2ff91a58b6b9b708fe738729e07b2450fe6acc3115dde87ae194d31df7fc42')
assert rejection['supersedes_positive_source_clearance']==ref(previous_path)
for p in sorted(P.iterdir()):
 if p.is_file():raw(p)
tests=doc(P/'corrected-results.json');assert tests['passed']==12
old_template=doc(Path(correction['rejected_template']['path']),correction['rejected_template']['sha256'])
new_template=doc(H/'command-template.json','0702dfb50ce9f1c8e29007f3a154d016de68f63b2efd65055926e9bded1c31f3')
expected=json.loads(json.dumps(old_template));expected['argv'][7]=correction['unchanged_source']['sha256'];assert expected==new_template
assert doc(H/'source-tests.json')['total']==10
report={'schema':'capture_v4_corrected_dispatch_template_independent_source_review_v1','reviewer':'hol_outer_peer',
 'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_review_passed':True,'blocking_findings':[],
 'candidate':ref(cp),'author_manifest':ref(H/'manifest.json'),'author_freeze':ref(H/'freeze.json'),'correction':ref(H/'correction.json'),
 'source':correction['unchanged_source'],'command_template':correction['corrected_template'],'rejected_template':correction['rejected_template'],
 'superseded_incorrect_review':ref(previous_path),'required_prior_rejection':ref(rejection_path),
 'checked_files':dict(sorted(checked.items())),
 'verification':{'independent_exact_argument_flow_checks':12,'author10_source_checks_inspected':True,'exactly_one_template_json_value_changed':True,
 'argument7_duplicates_argument6_exact_source_sha256':True,'all_source_bytes_unchanged':True,'exact_loader_source_pair_and_argv_handoff_executed_in_fixture':True,
 'exact_main_count_unpack_and_first_read_executed_with_fictional_reader':True,'old_template_refused_by_actual_source_read_contract':True,
 'request_path_remains_unchanged_metadata':True,'nineargv_loader_and_final_null_request_hash_slot_preserved':True},
 'scope':'Corrected dispatch source review for unchanged prepare.py9e3 plus only corrected template0702. The prior positive review1b2 is not a dispatch clearance and remains superseded by rejection1c851; only its authenticated source-body/caps/schema conservation observations are inherited.',
 'review_failure_preserved':'Root found the missed argv7 defect before actual capture. Prior54 checks compared the author-selected template delta to the same wrong assumption. This review validates the real loader-to-main source-hash flow and retains that failed review and exact counterexample.',
 'limitations':['Only source-selected pure argument statements were executed. The file reader was an explicit fictional recorder; the real loader, reader, capture main, actual request, binding and payloads were not executed or opened.',
 'Production source, fixed metadata paths,4282-input/1432216344-byte declared census, read passes, caps, request and terminal contracts remain unchanged. Actual capture/terminal acceptance and all downstream authorization remain root-owned.',
 'The corrected template is inert and grants no execution authority. Root must select its exact descriptor; the rejected template8ebf must not be dispatched.'],
 'real_loader_or_capture_main_called':False,'actual_capture_executed':False,'actual_binding_or_payload_read':False,
 'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
rr=save(C/'persistent-string-promotion-boundary-preparation-template-correction-independent-review-v4.json',report)
mr=save(P/'manifest.json',{'schema':'capture_v4_corrected_template_independent_manifest_v1','checked_files':{**dict(sorted(checked.items())),rr['path']:rr['sha256']},'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
fr=save(P/'freeze.json',{'schema':'capture_v4_corrected_template_independent_freeze_v1','review':rr,'manifest':mr,'source_review_passed':True,'blocking_findings':[],'checked_files_count':len(checked),'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'review':rr,'manifest':mr,'freeze':fr,'checked_files':len(checked),'source_review_passed':True,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
