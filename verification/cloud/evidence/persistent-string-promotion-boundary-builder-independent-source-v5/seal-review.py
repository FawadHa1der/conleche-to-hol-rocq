"""Seal the finite final-V5 source review without following any runtime maps."""
import datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-boundary-builder-source-v5';P=E/'persistent-string-promotion-boundary-builder-independent-source-v5'
checked={}
def raw(path,sha=None):
 b=path.read_bytes();h=hashlib.sha256(b).hexdigest()
 if sha is not None:assert h==sha,str(path)
 assert str(path)not in checked or checked[str(path)]==h
 checked[str(path)]=h;return b
def doc(path,sha=None):return json.loads(raw(path,sha))
def ref(path):return {'path':str(path),'sha256':checked[str(path)]}
def save(path,value):
 b=(json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
 with path.open('xb')as f:f.write(b)
 return {'path':str(path),'sha256':hashlib.sha256(b).hexdigest()}
cp=C/'persistent-string-promotion-boundary-builder-source-candidate-v5.json'
candidate=doc(cp,'4df29eefe1c6c4ee075797a65318e72b49ba5078d8bd5dd22f6c3a9cdd98f277')
manifest=doc(H/'manifest.json','0df756738b3feaf5a240d2934e5b10e776e601d5a8792a34d17c15aaa557abec')
doc(H/'freeze.json','1311e93ded7e32ec8954749ccf98e9719382de16ab38ae1d30c9b371deb22e41')
assert len(manifest['checked_files'])==27
for p,h in manifest['checked_files'].items():assert p.startswith(str(C)+'/');raw(Path(p),h)
raw(E/'persistent-string-promotion-boundary-builder-source-freeze-collection-v5.json')
for p in sorted(P.iterdir()):
 if p.is_file():raw(p)
result=doc(P/'results.json');assert result['passed']==11 and result['identical_function_class_definitions']==31
assert raw(P/'reproduced-selector-results.json')==raw(H/'final-source-test-results.json')
selector=doc(P/'reproduced-selector-results.json')
for p,h in selector['checked_files'].items():raw(Path(p),h)
assert candidate['source']=={'path':str(H/'materialize_boundary.py'),'sha256':'43efb916bc0ecc66a704a8bf9ad2314df7a9eb0a8577308126f287f6c0e87037'}
assert candidate['frozen_draft']=={'path':str(H/'materialize_boundary.draft.py'),'sha256':'c4263df605b4e301682bdd2f99d8cd56e9aa9b4164ca995913ecebf125a7ab5f'}
assert all(candidate[k]is False for k in ('ready','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete','actual_boundary_preparation_accepted','actual_gate_created'))
report={'schema':'persistent_string_promotion_boundary_builder_independent_source_review_v5','reviewer':'hol_outer_peer',
 'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_review_passed':True,'blocking_findings':[],
 'source':candidate['source'],'frozen_draft':candidate['frozen_draft'],'candidate':ref(cp),
 'author_manifest':ref(H/'manifest.json'),'author_freeze':ref(H/'freeze.json'),'contract':candidate['contract'],
 'source_root':{'path':str(C/'persistent-string-promotion-recovery-root-source-review-v10.json'),'sha256':'6b2d66761dccf5d2a4ed408e90bf4e306ad2d22618c76d7f5fe9230c7de82f23'},
 'source_peer':{'path':str(C/'persistent-string-promotion-recovery-independent-source-review-v10.json'),'sha256':'df2e67d102bf730f53e76e890876e3f04ca5a25381f38ff7aa3bd841a8f66561'},
 'checked_files':dict(sorted(checked.items())),
 'verification':{'independent_narrow_checks_passed':11,'identical_function_class_definitions':31,'author_source_files_rehashed':27,
 'exact_source_selector_reproduced_byte_identically':True,'only_changed_source_refs':['source_root','source_peer'],
 'all_bytes_outside_sources_assignment_unchanged':True,'all_other_module_ast_unchanged':True,'frozen_draft_unchanged':True},
 'scope':'Narrow finalization of the already independently reviewed V5 draft; only its two V10 source-review hashes are filled. Complete V10 source semantics and inherited source/fictional test evidence remain bound by the exact prior root/peer clearances.',
 'limitations':['The root source-review metadata was authenticated, but its886-entry runtime/source map was not followed by this narrow audit.',
 'The source is final; the candidate still grants no actual preparation, issuance, dispatch or proof authority. Complete real input/history capture, fresh absence, independent actual boundary review and explicit root issuance remain required.',
 'No actual payload/archive/process/resource/job/compiler/Git operation, current runtime identity observation, prepare or materialize call was performed.'],
 'runtime_metadata_maps_followed':False,'actual_inputs_opened':False,'actual_prepare_or_materialize_called':False,
 'actual_gate_created':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
report_ref=save(C/'persistent-string-promotion-boundary-builder-independent-source-review-v5.json',report)
manifest_ref=save(P/'manifest.json',{'schema':'persistent_string_promotion_v5_independent_final_source_manifest_v1','checked_files':{**dict(sorted(checked.items())),report_ref['path']:report_ref['sha256']},'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze_ref=save(P/'freeze.json',{'schema':'persistent_string_promotion_v5_independent_final_source_freeze_v1','review':report_ref,'manifest':manifest_ref,'source_review_passed':True,'blocking_findings':[],'checked_files_count':len(checked),'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'review':report_ref,'manifest':manifest_ref,'freeze':freeze_ref,'checked_files':len(checked),'source_review_passed':True,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
