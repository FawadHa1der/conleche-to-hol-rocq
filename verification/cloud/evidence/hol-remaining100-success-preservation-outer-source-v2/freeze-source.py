"""Freeze additive source metadata only; no operational dispatch."""
import ast,datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
OLD=E/'hol-remaining100-success-preservation-source-v1';H=E/'hol-remaining100-success-preservation-outer-source-v2'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save(p,v):
 with p.open('x') as f:json.dump(v,f,sort_keys=True,indent=2);f.write('\n')
prior_manifest=json.loads((OLD/'manifest.json').read_bytes());pins=dict(prior_manifest['checked_files'])
assert all(sha(Path(p))==d for p,d in pins.items())
for p in [OLD/'manifest.json',OLD/'freeze.json',C/'hol-remaining100-success-preservation-source-candidate-v1.json']:pins[str(p)]=sha(p)
ns={'Path':Path}
for n in ast.parse((H/'launcher.py').read_bytes()).body:
 if isinstance(n,ast.Assign):exec(compile(ast.Module(body=[n],type_ignores=[]),'source-constants','exec'),ns)
template=json.loads((OLD/'root-disposition-template.json').read_bytes())
template['checked_files'].pop(str(OLD/'launcher.py'));template['checked_files'][str(H/'launcher.py')]=sha(H/'launcher.py')
save(H/'root-disposition-template.json',template)
command=json.loads((OLD/'outer-command-template.json').read_bytes());command['root_disposition_path']=str(ns['REVIEW'])
command['argv'][5:8]=[str(H/'launcher.py'),sha(H/'launcher.py'),sha(H/'launcher.py')]
save(H/'outer-command-template.json',command)
names=['build-source.py','launcher.py','delta.diff','source-finding.json','test-inherited-outer-pure.py',
       'test-boundary-pure.py','inherited-outer-pure-results.json','boundary-pure-results.json','test-tool-collection.json',
       'CONTRACT.md','root-disposition-template.json','outer-command-template.json','freeze-source.py']
pins.update({str(H/n):sha(H/n) for n in names})
manifest={'schema':'hol_remaining100_success_preservation_source_manifest_v2','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'checked_files':dict(sorted(pins.items())),'checked_source_and_inventory_metadata_only':True,
 'input_paths_within_inventory_are_labels_not_source_review_read_authority':True,'current_source_check_count':130,
 'all_prior_frozen_bytes_unchanged':True,'archive_or_outer_executed':False,'proof_acceptance':False,'full_port_complete':False}
save(H/'manifest.json',manifest)
save(H/'freeze.json',{'schema':'hol_remaining100_success_preservation_source_freeze_v2','manifest':{'path':str(H/'manifest.json'),'sha256':sha(H/'manifest.json')},
 'all_checked_files_reread':all(sha(Path(p))==d for p,d in pins.items()),'actual_archive':None,'actual_collection':None,
 'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
prior=json.loads((C/'hol-remaining100-success-preservation-source-candidate-v1.json').read_bytes())
candidate={**prior,'schema':'hol_remaining100_success_preservation_source_candidate_v2',
 'manifest':{'path':str(H/'manifest.json'),'sha256':sha(H/'manifest.json')},'freeze':{'path':str(H/'freeze.json'),'sha256':sha(H/'freeze.json')},
 'outer':{'path':str(H/'launcher.py'),'sha256':sha(H/'launcher.py')},'source_checks_passed':130,
 'supersedes_only_outer_source':{'path':str(OLD/'launcher.py'),'sha256':sha(OLD/'launcher.py')},
 'source_finding':{'path':str(H/'source-finding.json'),'sha256':sha(H/'source-finding.json')}}
out=C/'hol-remaining100-success-preservation-source-candidate-v2.json';save(out,candidate)
print(json.dumps({'candidate_sha256':sha(out),'manifest_sha256':sha(H/'manifest.json'),'freeze_sha256':sha(H/'freeze.json'),'source_paths':len(pins)},sort_keys=True))
