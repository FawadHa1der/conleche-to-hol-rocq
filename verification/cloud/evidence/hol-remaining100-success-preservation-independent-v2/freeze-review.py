"""Freeze only the explicit source/control review and locally authored evidence."""
import datetime,hashlib,json
from pathlib import Path
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud'); E=C/'evidence'
H=E/'hol-remaining100-success-preservation-independent-v2'
S=E/'hol-remaining100-success-preservation-outer-source-v2'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save(p,v):
 with p.open('x') as f:json.dump(v,f,sort_keys=True,indent=2,allow_nan=False);f.write('\n')
def ref(p):return {'path':str(p),'sha256':sha(p)}
pins=json.loads((S/'manifest.json').read_bytes())['checked_files']
assert len(pins)==51 and all(sha(Path(p))==h for p,h in pins.items())
extra={S/'manifest.json':'f247f52f3fc24750513df9c81ee4efadb041a0e549b0f3fa9effaee3062716f6',
 S/'freeze.json':'99ef4f5984e6aeaa5eb1d4d3f9b2947ad547238c02ecc22c692cb2a10afc07ec',
 C/'hol-remaining100-success-preservation-source-candidate-v2.json':'3f54eac522f28ab212539f738c228fa0620c8d71c79c7a68d58e2e5fcb466e86'}
for p,h in extra.items():assert sha(p)==h;pins[str(p)]=h
own=['check-source.py','REVIEW.md','freeze-review.py','tool-collection.json',
 'adapted-test-pure.py','adapted-test-inherited-outer-pure.py','adapted-test-boundary-pure.py',
 'reproduced-worker-results.json','reproduced-outer-results.json','reproduced-boundary-results.json',
 'author-reproduction.json','independent-results.json']
for name in own:pins[str(H/name)]=sha(H/name)
r=json.loads((H/'independent-results.json').read_bytes());assert r['total']==69 and r['reproduced_author_cases']==130
report={'schema':'hol_remaining100_success_preservation_independent_source_review_v2',
 'reviewer':'hol_audit_recipe_recovery','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'scope':'finite_source_and_retained_inventory_metadata_only_no_operational_execution',
 'source_review_passed':True,'blocking_findings':[], 'checked_files':dict(sorted(pins.items())),
 'source_candidate':ref(C/'hol-remaining100-success-preservation-source-candidate-v2.json'),
 'source_manifest':ref(S/'manifest.json'),'source_freeze':ref(S/'freeze.json'),
 'retained_v1_finding':ref(S/'source-finding.json'),'v1_outer_cleared':False,
 'v2_identity_failure_boundary_corrected':True,'worker_recipe_unchanged':True,
 'author_cases_reproduced':130,'independent_checks':69,'independent_counts':r['counts'],
 'narrative':ref(H/'REVIEW.md'),'test_result':ref(H/'independent-results.json'),
 'test_tool_collection':ref(H/'tool-collection.json'),'all_declared_source_pins_reread_unchanged':True,
 'actual_archive':None,'actual_portable_parts':None,'actual_job':None,
 'original_tool_terminal_collected':False,'original_parent_exit_reobserved':False,
 'compiler_launch_authorized':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
rp=C/'hol-remaining100-success-preservation-independent-source-review-v2.json';save(rp,report)
manifest={'schema':'hol_remaining100_success_preservation_independent_source_manifest_v2',
 'checked_files':dict(sorted({**pins,str(rp):sha(rp)}.items())),
 'proof_acceptance':False,'full_port_complete':False};save(H/'manifest.json',manifest)
freeze={'schema':'hol_remaining100_success_preservation_independent_source_freeze_v2',
 'report':ref(rp),'manifest':ref(H/'manifest.json'),'proof_acceptance':False,'full_port_complete':False}
save(H/'freeze.json',freeze)
print(json.dumps({'report':ref(rp),'manifest':ref(H/'manifest.json'),'freeze':ref(H/'freeze.json')},sort_keys=True))
