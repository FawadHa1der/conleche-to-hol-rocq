import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');H=Path(__file__).parent;D=H.parent;A=D/'assembler-source-v1'
def sha(raw):return hashlib.sha256(raw).hexdigest()
def save(name,value):
 raw=(json.dumps(value,sort_keys=True,indent=2)+'\n').encode()
 with(H/name).open('xb')as f:f.write(raw)
 return {'path':str(H/name),'sha256':sha(raw)}
checks=json.loads((H/'draft03-checks.json').read_bytes());assert not checks['blocking_findings'] and checks['check_count']==212
pins=dict(checks['checked_files'])
for p in sorted(H.iterdir()):
 assert p.is_file() and p.stat().st_size<=32*2**20
 pins[str(p)]=sha(p.read_bytes())
for p,h in pins.items():
 q=Path(p);assert q.is_relative_to(R/'verification/cloud') and q.stat().st_size<=32*2**20 and sha(q.read_bytes())==h,p
source={'path':str(A/'planner.draft03.py'),'sha256':'ec1c0319b1aae65a35e3ceec885f41b9029b7db0fe7a5ef22247b96f13afc917'};assert pins[source['path']]==source['sha256']
review={'schema':'promotion_v13_selection_planner_independent_source_review_v1','reviewer':'gen5_actual_peer_resume','reviewer_role':'independent_implementation_reviewer_prior_contract_author','source':source,'source_review_passed':True,'blocking_findings':[],'checked_files':pins,'owned_checks':{'path':str(H/'draft03-checks.json'),'sha256':sha((H/'draft03-checks.json').read_bytes()),'count':212},'report':{'path':str(H/'REPORT.md'),'sha256':sha((H/'REPORT.md').read_bytes())},'review_scope':'Pure held declaration planner only; exact fixed metadata and explicitly fictional pending review records in memory.','source_author':'root','actual_resolved_selection_derived':False,'concrete_runtime_binding_emitted':False,'complete_phase_budget_admitted':False,'payload_stat_census_performed':False,'payload_contents_read':False,'provider_called':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
rr=save('review.json',review);files={**pins,rr['path']:rr['sha256']}
mr=save('manifest.json',{'schema':'promotion_v13_selection_planner_independent_manifest_v1','files':files,'file_count':len(files),'source_review_passed':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
fr=save('freeze.json',{'schema':'promotion_v13_selection_planner_independent_freeze_v1','source':source,'review':rr,'manifest':mr,'files_immutable':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'review':rr,'manifest':mr,'freeze':fr,'checked_files':len(pins),'checks':212}))
