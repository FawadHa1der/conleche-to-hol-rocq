"""Root applicability review of immutable sources and a one-field contract delta."""
import ast,datetime,hashlib,json,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';P='persistent-string-promotion-';H=E/(P+'capture-v8-source-applicability-v1');checked={}
def raw(p,h=None):
 p=Path(p);s=p.lstat();assert p.is_relative_to(C)and p.resolve()==p and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*2**20
 b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or d==h,p;checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(raw(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
ap=H/'source-applicability.json';author=doc(ap,'923b00cc3c0a2d1184459d88e4282e20b68c70ee16f9801dc1338a922bf8ae07')
pp=C/(P+'capture-v8-source-applicability-independent-review-v1.json');peer=doc(pp,'f7f148523b1995129d4c4bc0e2200a27667e3b63c48ef6fa17ede63b3c617f48')
assert peer['source_applicability_review_passed']is True and peer['blocking_findings']==[]
for p,h in peer['checked_files'].items():raw(p,h)
manifest=doc(H/'manifest.json','cefa975c6342525f5549702696990bd49d990e706647ba8841354403454f2a14')
for p,h in manifest['files'].items():raw(p,h)
doc(H/'freeze.json','72dc905376aa4bf6ac042171001c77b7cacdc35c9af6725ac6fc3f66b5d1e9dd')
oldref=author['historical_acceptance_contract'];newref=author['selected_acceptance_contract']
old,new=doc(oldref['path'],oldref['sha256']),doc(newref['path'],newref['sha256'])
assert old.keys()==new.keys()and [k for k in old if old[k]!=new[k]]==['tool_terminal_collection_path']
assert old['tool_terminal_collection_path']==str(E/(P+'boundary-preparation-root-launch-v7/tool-terminal-collection.json'))
assert new['tool_terminal_collection_path']==str(E/(P+'boundary-preparation-root-launch-v8/tool-terminal-collection.json'))
assert oldref['sha256']=='f283b7bcb1758d04bdf91f05b6483842cce416a0492d85058abd04c99a2b4e0c'and newref['sha256']=='1a115ef74dc468cf4032004c5cb49a23b790a8990188e2264bb937fc329b8a3d'
for name,r in author['sources'].items():
 source=raw(r['path'],r['sha256'])
 assert not any(isinstance(n,ast.Constant)and n.value=='current_acceptance_contract'for n in ast.walk(ast.parse(source)))
 reviewref=author['immutable_root_source_reviews'][name+'_root'];review=doc(reviewref['path'],reviewref['sha256'])
 assert review['issuer']=='root'and review['source_review_passed']is True and review['blocking_findings']==[]
 assert review['checked_files'][r['path']]==r['sha256']
 if name in ('writer','collector'):assert review['current_acceptance_contract']==oldref
for v in (author,peer):
 assert v['execution_authorization']is False and v['proof_acceptance']is False and v['full_port_complete']is False
assert author['frozen_review_current_acceptance_contract_fields_are_historical_V7']is True
assert author['future_driver_root_review_and_capsule_must_bind_applicability_record_and_independent_root_clearance']is True
assert author['operational_sources_consume_external_contract_selection_field']is False
raw(Path(__file__).resolve())
record={'schema':'persistent_string_promotion_capture_v8_source_applicability_root_review_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_applicability_review_passed':True,'blocking_findings':[],'author_record':ref(ap),'independent_review':ref(pp),'checked_files':dict(sorted(checked.items())),'historical_acceptance_contract':oldref,'selected_acceptance_contract':newref,'changed_contract_fields':['tool_terminal_collection_path'],'immutable_root_source_reviews':author['immutable_root_source_reviews'],'sources':author['sources'],'frozen_review_current_acceptance_contract_fields_are_historical_V7':True,'future_driver_root_review_and_capsule_must_bind_applicability_record_and_independent_root_clearance':True,'runtime_predicates_unchanged':True,'actual_capture_acceptance_issued':False,'actual_runtime_operation_executed':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
out=C/(P+'capture-v8-source-applicability-root-review-v1.json');b=(json.dumps(record,sort_keys=True,indent=2)+'\n').encode();out.open('xb').write(b)
print(json.dumps({'root_review':str(out),'sha256':hashlib.sha256(b).hexdigest(),'checked_files':len(checked),'full_port_complete':False}))
