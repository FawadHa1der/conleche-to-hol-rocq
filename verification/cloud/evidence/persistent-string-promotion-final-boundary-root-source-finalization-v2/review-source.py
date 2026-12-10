"""Root source finalization; no actual boundary review or input capture."""
import datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-final-boundary-review-source-v2';P=E/'persistent-string-promotion-final-boundary-review-v2-protocol-peer-v1';checked={}
def raw(p,d=None):
    p=Path(p);assert p.is_absolute() and p.stat().st_size<=64*2**20
    b=p.read_bytes();s=hashlib.sha256(b).hexdigest();assert d is None or s==d,(str(p),s,d)
    assert str(p) not in checked or checked[str(p)]==s;checked[str(p)]=s;return b
def doc(p,d=None):return json.loads(raw(p,d))
def refs(m):
    for p,d in m.items():raw(p,d)
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
candidate=doc(C/'persistent-string-promotion-final-boundary-review-source-candidate-v2.json','d68e1054727d6118edbd9000e5d4e78886bed3f2fc0320b03b6cc2a5b7451fe6')
for v in candidate.values():
    if type(v)is dict and set(v)=={'path','sha256'}:raw(v['path'],v['sha256'])
manifest=doc(H/'manifest.json','a41194d373b91ccaaa5443baf8a20e1ac6cc379122ee8c68efe9e18cda922705');assert len(manifest['checked_files'])==152;refs(manifest['checked_files'])
doc(E/'persistent-string-promotion-final-boundary-review-source-freeze-collection-v2.json','bbec83696cb4bf5b8b1f2452fa514344ebd438dc65b2e0cd377cd9bddbb3ab8a')
peer=doc(P/'review.json','a0b5b5ef49b102f500a3457f2e91be4ba036b5740f953eb4bd9c7a8e2adbba90');assert peer['source_review_passed_within_scope']is True and peer['blocking_findings']==[] and peer['independent_check_count']==125
pm=doc(P/'manifest.json','66ba709f595377a8cd134959baad60502963cceb9343a89b181c57ee76902569')
for p,v in pm['files'].items():assert len(raw(p,v['sha256']))==v['bytes']
writerp=C/'persistent-string-promotion-gate-materialization-root-source-review-v1.json';writer=doc(writerp,'d0f572f4c52d6a9e52a7a7ec79ee8bcfb2c81725ed55dadd5aaa758152c5e89f');assert writer['source_review_passed']is True and writer['blocking_findings']==[];refs(writer['checked_files'])
requirements=doc(H/'writer-closure-requirements.json','589234b3985f344ce96e5746f3c84357fbd5fc0058e702573ea7413e8b4b3c4d');assert requirements['required_writer_root_checked_files']==writer['checked_files']
refs(requirements['fixed_source_control_pins'])
held=doc(E/'persistent-string-promotion-final-boundary-review-held-draft-inventory-v1.json','c954da1bdf6fcc6d73dd35e723d287cac41dfa854afdc8ade218c59d50ecbc48')
refs(held['checked_files'])
source=raw(H/'review.py','af9593df5b1547000274bf5c8b481048f6bb320c33153d78691761b616ee3f1b');ns={'__name__':'_root_review_source_constants','__file__':str(H/'review.py')};exec(compile(source,str(H/'review.py'),'exec'),ns)
for p,d in ns['SOURCES'].values():raw(p,d)
refs(ns['BOOTSTRAP_SOURCES']);refs(ns['REQUIRED_CONTROL_PINS'])
contract=doc(H/'CONTRACT.json','d38e9ff1655e2790094e7b10f27ecc0572cccc3ae6d9e75c31770e4ad3424da2')
template=doc(H/'command-template.json','869b8ba5a6887f81282be861cbc4d118d1b17e8d219a6515adcefaf0e87c74dd');capsule=doc(H/'capsule-template.json','7bd91acd066a0170e6065b907f20be6ee108d0b510839631b9eff444825dad29');terminal=doc(H/'terminal-collection-contract.json','20a248680318c4ec02dc33dc8d59a5e51cc8c4e23432053fed61fd216506dfef')
loader=raw(E/'hol-completed-audit-failure-preservation-source-v1/exact-source-dispatch-guard.py.txt','3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694').decode()
argv=template['argv'];assert len(argv)==9 and argv[-1]is None and argv[4]==loader and argv[5:8]==[str(H/'review.py'),hashlib.sha256(source).hexdigest(),hashlib.sha256(source).hexdigest()]
assert len(capsule)==20 and capsule['input_refs']=={} and len(terminal['successful_outcome_fields'])==19 and len(terminal['collection_fields'])==11
assert all(capsule[k]is False for k in ('actual_review_authorized','all_relevant_controls_listed','no_intervening_command_jobs','proof_acceptance','full_port_complete'))
assert manifest['author_source_cases']==72 and manifest['independent_source_cases']==125
record={'schema':'persistent_string_promotion_final_boundary_review_root_source_review_v2','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source':ref(H/'review.py'),'independent_source_review':ref(P/'review.json'),'checked_files':dict(sorted(checked.items())),'source_review_passed':True,'blocking_findings':[],'root_read_complete_driver_capture_helper_and_contract':True,'source_protocol_author_checks':72,'source_protocol_independent_checks':125,'writer_root_source_clearance':ref(writerp),'scope':'Source clearance only. The exact complete physical two-pass independent review, full unchanged production prepare, actual preparation/scan terminals, source closure, retained failure controls and actual root terminal acceptance remain mandatory. Held V1 is evidence only. No actual boundary or compiler authority is granted by this record.','execution_authorization':False,'actual_boundary_review_passed':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
p=C/'persistent-string-promotion-final-boundary-review-root-source-review-v2.json';b=(json.dumps(record,sort_keys=True,indent=2,allow_nan=False)+'\n').encode();p.open('xb').write(b)
print(json.dumps({'root_review':{'path':str(p),'sha256':hashlib.sha256(b).hexdigest()},'checked_files':len(checked),'full_port_complete':False}))
