import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-final-absence-source-v1'
P=E/'persistent-string-promotion-final-absence-independent-source-v1'
OUT=C/'persistent-string-promotion-final-absence-independent-source-review-v1.json'
pins={}
def bind(p,h=None):
 raw=p.read_bytes();actual=hashlib.sha256(raw).hexdigest()
 if h is not None:assert actual==h,str(p)
 assert str(p)not in pins or pins[str(p)]==actual
 pins[str(p)]=actual;return raw
def ref(p):return {'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}
def save(p,v):
 with p.open('x')as f:f.write(json.dumps(v,indent=2,sort_keys=True)+'\n')
bind(H/'collector.py','ef05c85a8b796618abbb73b77996f9bfccf52c421c97672cf5be731dedb05482')
manifest=json.loads(bind(H/'manifest.json','09d4eb061191699a9ae73f92704b4ac6adcb9cf568dfa4a9f2e8e31d80208536'))
bind(H/'freeze.json','564722a3c77cbcaaf5970991aaa946a519a81cca132653803e1927d0e76eccb2')
bind(C/'persistent-string-promotion-final-absence-source-candidate-v1.json','7a24b7a6180110541a5196356487c7f84044ad349cd205efdc2a5f9ca4228d15')
for p,h in manifest['checked_files'].items():bind(Path(p),h)
for p in sorted(P.iterdir()):
 if p.is_file():bind(p)
witness=json.loads((P/'append-order-witness.stdout').read_bytes())
assert witness['unchanged_V8_absence_accepts_full_append_order_vector']is True and witness['collector_V1_rejects_same_vector']is True
review={'schema':'persistent_string_promotion_final_absence_independent_source_review_v1','reviewer':'v8_materializer_peer',
 'source':ref(H/'collector.py'),'source_manifest':ref(H/'manifest.json'),'source_freeze':ref(H/'freeze.json'),
 'source_review_passed':False,'blocking_findings':[{'id':'prepared_leader_append_order_mismatch','detail':'V1 requires globally sorted leaders, incompatible with unchanged V8 context-plus-receipts append order.','witness':ref(P/'append-order-witness.stdout')}],
 'checked_files':dict(sorted(pins.items())),'witness_tool_collection':ref(P/'append-order-witness-tool-collection.json'),
 'review_narrative':ref(P/'REVIEW.md'),'actual_prepared_or_runtime_records_read':False,'actual_scan_called':False,
 'author_declared_check_count':44,'author_suite_rerun_after_blocker':False,'frozen_author_source_unchanged':True,
 'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
save(OUT,review);bind(OUT)
m={'schema':'persistent_string_promotion_final_absence_independent_source_manifest_v1','checked_files':dict(sorted(pins.items())),
 'file_count':len(pins),'source_review_passed':False,'proof_acceptance':False,'full_port_complete':False}
save(P/'manifest.json',m)
save(P/'freeze.json',{'schema':'persistent_string_promotion_final_absence_independent_source_freeze_v1','review':ref(OUT),
 'manifest':ref(P/'manifest.json'),'source_review_passed':False,'proof_acceptance':False,'full_port_complete':False})
for p,h in pins.items():assert hashlib.sha256(Path(p).read_bytes()).hexdigest()==h
print(json.dumps({'review':ref(OUT),'manifest':ref(P/'manifest.json'),'freeze':ref(P/'freeze.json'),'file_count':len(pins)},sort_keys=True))
