"""Freeze source-only packet. No operational helper or target source is dispatched."""
import ast,datetime,difflib,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'hol-remaining100-success-preservation-source-v1';I=E/'hol-remaining100-success-preservation-inventory-v1'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save(p,v):
 with p.open('x') as f:json.dump(v,f,sort_keys=True,indent=2,allow_nan=False);f.write('\n')
old=E/'preserve-hol-completed-audit-failure-v1.py';oldouter=E/'hol-completed-audit-portable-source-v1/launcher.py'
for prior,new,name in [(old,H/'worker.py','worker-delta.diff'),(oldouter,H/'launcher.py','outer-delta.diff')]:
 with (H/name).open('x') as f:f.writelines(difflib.unified_diff(prior.read_text().splitlines(True),new.read_text().splitlines(True),fromfile=str(prior),tofile=str(new)))
ns={'Path':Path}
for node in ast.parse((H/'launcher.py').read_bytes()).body:
 if isinstance(node,ast.Assign):exec(compile(ast.Module(body=[node],type_ignores=[]),'source-constants','exec'),ns)
fixed={str(ns[key]):(sha(H/'launcher.py') if key=='SELF' else ns[key+'_SHA']) for key in
       ('SELF','RECIPE','WORKER','GUARD','RUNNER','ABSENCE','ROOT_ACCEPTANCE')}
template={'schema':'hol_remaining100_success_preservation_outer_root_disposition_v1','issuer':'root','issued_utc':None,
 'source_review_passed':False,'blocking_findings':['independent/root source review and fresh one-shot scheduling remain pending'],
 'checked_files':fixed,'independent_source_review':None,'one_shot':False,'serial_slot_assigned':False,
 'no_intervening_actual_jobs_since_pinned_absence':False,'proof_acceptance':False,'full_port_complete':False}
save(H/'root-disposition-template.json',template)
recipe=json.loads((H/'launch-recipe.json').read_bytes());loader=(H/'exact-source-dispatch-guard.py.txt').read_text()
outer_argv=[recipe['python']['path'],'-I','-B','-c',loader,str(H/'launcher.py'),sha(H/'launcher.py'),sha(H/'launcher.py'),None]
save(H/'outer-command-template.json',{'schema':'hol_remaining100_success_preservation_outer_command_template_v1',
 'argv':outer_argv,'only_null_slot':'final exact root disposition SHA256 after issuance','root_disposition_path':str(ns['REVIEW']),
 'cwd':str(R),'actual_command_request':None,'actual_session_id':None,'actual_terminal':None,
 'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False})
own=['CONTRACT.md','worker-body.py.txt','worker.py','build-source.py','extra-controls.json','inherited-helper-asts.json',
 'build-recipe-outer.py','build-recipe-outer-v2.py','build-recipe-outer-v2.diff','source-build-refusal-v1.json',
 'exact-source-dispatch-guard.py.txt','launch-recipe.json','launcher.py','test-pure.py','pure-results.json',
 'test-outer-pure.py','outer-pure-results.json','test-tool-collection.json','worker-delta.diff','outer-delta.diff',
 'root-disposition-template.json','outer-command-template.json','freeze-source.py']
inventory=['initial-census.json','union-census.json','union-census-v2.json','freeze-inventory.py','inventory.json',
           'inventory-observation.json','inventory-tool-collection.json']
sources=[old,oldouter,E/'hol-completed-audit-failure-preservation-source-v1/launch-recipe.json',
         E/'guard-hol-remaining100-completed-audit-v3.py',C/'linux_job.py']
pins={str(p):sha(p) for p in [*[H/n for n in own],*[I/n for n in inventory],*sources]}
manifest={'schema':'hol_remaining100_success_preservation_source_manifest_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'checked_files':dict(sorted(pins.items())),'checked_source_and_inventory_metadata_only':True,
 'input_paths_within_inventory_are_labels_not_source_review_read_authority':True,
 'source_check_count':108,'archive_or_outer_executed':False,'proof_acceptance':False,'full_port_complete':False}
save(H/'manifest.json',manifest)
save(H/'freeze.json',{'schema':'hol_remaining100_success_preservation_source_freeze_v1','manifest':{'path':str(H/'manifest.json'),'sha256':sha(H/'manifest.json')},
 'all_checked_files_reread':all(sha(Path(p))==d for p,d in pins.items()),'actual_archive':None,'actual_collection':None,
 'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
candidate={'schema':'hol_remaining100_success_preservation_source_candidate_v1',
 'scope':'source design for serial complete selected producer/auditor/root-evidence byte preservation with explicit legacy payload dependency',
 'manifest':{'path':str(H/'manifest.json'),'sha256':sha(H/'manifest.json')},
 'freeze':{'path':str(H/'freeze.json'),'sha256':sha(H/'freeze.json')},
 'worker':{'path':str(H/'worker.py'),'sha256':sha(H/'worker.py')},
 'outer':{'path':str(H/'launcher.py'),'sha256':sha(H/'launcher.py')},
 'recipe':{'path':str(H/'launch-recipe.json'),'sha256':sha(H/'launch-recipe.json')},
 'inventory':{'path':str(I/'inventory.json'),'sha256':sha(I/'inventory.json')},
 'source_checks_passed':108,'independent_source_review':None,'root_source_review':None,
 'actual_root_disposition':None,'actual_resource_or_absence':None,'actual_job':None,'actual_archive':None,'actual_portable_parts':None,
 'whole_portable_preservation_complete':False,'ready':False,'execution_authorization':False,
 'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
out=C/'hol-remaining100-success-preservation-source-candidate-v1.json';save(out,candidate)
print(json.dumps({'candidate_sha256':sha(out),'manifest_sha256':sha(H/'manifest.json'),'freeze_sha256':sha(H/'freeze.json'),'source_paths':len(pins)},sort_keys=True))
