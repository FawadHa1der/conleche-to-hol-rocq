import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');E=R/'verification/cloud/evidence';H=Path(__file__).parent;T=E/'persistent-string-promotion-v13-downstream-summary-integration-source-v1'
def digest(raw):return hashlib.sha256(raw).hexdigest()
def save(name,value):
 raw=(json.dumps(value,sort_keys=True,indent=2)+'\n').encode()
 with(H/name).open('xb')as f:f.write(raw)
 return {'path':str(H/name),'sha256':digest(raw)}
checks=json.loads((H/'checks.json').read_bytes());pins=dict(checks['checked_files'])
extra={str(T/'freeze-tool-return.json'):'e6698280fe62191928a44557d219396db153498e9e9c76366686e15c70ddd522',str(R/'verification/cloud/persistent-string-promotion-targeted-compact-metadata-root-source-review-v1.json'):'7ac7a529b4bf76a1dc02585c4c90773cd8650ac8cbc0d720f9a5f04b76b33428',str(E/'persistent-string-promotion-v13-phase-buffer-budget-independent-v1/review.json'):'8d3792a97f7e356de2df81dd1814e3bd893bab46911cad99ee7f34fc19cb236c',str(E/'persistent-string-promotion-boundary-selection-v10-draft/phase-ledger-clarification-v1.json'):'3fb98b5286e87873671e0df6470bf749f264720cd866e0f2256fa9641b12db13'}
for p,h in extra.items():
 assert p not in pins or pins[p]==h
 pins[p]=h
for p in sorted(H.iterdir()):
 assert p.is_file() and p.stat().st_size<=16*2**20
 pins[str(p)]=digest(p.read_bytes())
for p,h in pins.items():
 path=Path(p);assert path.is_relative_to(R/'verification/cloud') and path.stat().st_size<=16*2**20 and digest(path.read_bytes())==h,p
review={'schema':'promotion_v13_downstream_summary_integration_independent_review_v1','reviewer':'gen5_actual_peer_resume','reviewer_role':'independent_source_reviewer_not_implementation_author','source':{'path':str(T/'build.py'),'sha256':'3a25e4cc1e7e5e7d0b2bccbd93294dcf1ad28482dc5608a3bb44ccb4d942289f'},'source_review_passed':True,'blocking_findings':[],'checked_files':pins,'owned_checks':{'path':str(H/'checks.json'),'sha256':digest((H/'checks.json').read_bytes()),'count':checks['check_count']},'scope':'Frozen held three-role transform, retained loader/public API, and owned fictional interfaces; no concrete role issuance or final phase feasibility.','phase_accounting_report':{'path':str(H/'REPORT.md'),'sha256':digest((H/'REPORT.md').read_bytes())},'concrete_sources_generated':False,'actual_selection_emitted':False,'final_phase_budget_verified':False,'execution_authorization':False,'production_entrypoints_executed':False,'provider_called':False,'physical_payload_read':False,'current_absence_observed':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
review_ref=save('review.json',review);manifest_pins={**pins,review_ref['path']:review_ref['sha256']}
manifest_ref=save('manifest.json',{'schema':'promotion_v13_downstream_summary_integration_independent_manifest_v1','files':manifest_pins,'file_count':len(manifest_pins),'scope':'Finite source and retained metadata only','execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze_ref=save('freeze.json',{'schema':'promotion_v13_downstream_summary_integration_independent_freeze_v1','review':review_ref,'manifest':manifest_ref,'files_immutable':True,'source_review_passed':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'review':review_ref,'manifest':manifest_ref,'freeze':freeze_ref,'checked_files':len(pins),'checks':checks['check_count']}))
