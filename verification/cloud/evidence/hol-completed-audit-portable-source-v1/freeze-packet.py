"""Freeze explicit finite source/metadata. The whole archive is never opened."""
from pathlib import Path
import hashlib,json
ROOT=Path('/workspace/conleche-to-hol-rocq');C=ROOT/'verification/cloud';E=C/'evidence';HERE=E/'hol-completed-audit-portable-source-v1'
def ref(path,expected=None):
    raw=path.read_bytes();digest=hashlib.sha256(raw).hexdigest();assert expected is None or digest==expected
    return {'path':str(path),'sha256':digest,'bytes':len(raw)}
def save(path,value):
    with path.open('x')as f:json.dump(value,f,sort_keys=True,indent=2,allow_nan=False);f.write('\n')
    return ref(path)
worker=ref(HERE/'worker.py','a48ae1efc6c9c02fe1b018c3b6be504fe341232b3b53fabade418aa40ae09385')
outer=ref(HERE/'launcher.py','a1a9dcd6ef01efa5da2b0b25c512cdbb4124c6a5f922f7f8c8f5f1ffae88df66')
recipe=ref(HERE/'launch-recipe.json','56f2934e28d10f3f3d17378f12a5f1d027712cdd1acc6187ed67e740e11c805f')
source_inputs=json.loads((HERE/'source-input-pins.json').read_bytes())
runtime_metadata=source_inputs['permitted_runtime_metadata']
source_refs=source_inputs['sources']
for item in source_refs:ref(Path(item['path']),item['sha256'])
metadata_refs=[]
for path,digest in runtime_metadata.items():
    source=ref(Path(path),digest)
    if not Path(path).is_relative_to(ROOT):
        assert Path(path).name=='receipt.json' and digest=='de0923d5feefd8215b14a099ac351b46538acba8ef63f82857f2e16ffde5e079'
        saved=HERE/'retained-preservation-receipt.json'
        with saved.open('xb')as f:f.write(Path(path).read_bytes())
        metadata_refs.append(ref(saved,digest))
    else:metadata_refs.append(source)
tests=[json.loads((HERE/name).read_bytes())for name in('pure-worker-results-v1.json','pure-outer-results-v1.json')]
assert tests[0]['passed']==tests[0]['total']==51 and tests[0]['worker_sha256']==worker['sha256']
assert tests[1]['passed']==tests[1]['total']==66 and tests[1]['source_sha256']==outer['sha256']
dispatch=next(r for r in source_refs if r['path'].endswith('/exact-source-dispatch-guard.py.txt'))
python='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'
command=save(HERE/'outer-command-template.json',{'schema':'hol_completed_audit_portable_outer_command_template_v1',
    'argv':[python,'-I','-B','-c',Path(dispatch['path']).read_text(),outer['path'],outer['sha256'],outer['sha256'],'ROOT_DISPOSITION_SHA256'],
    'cwd':str(ROOT),'only_placeholder':'ROOT_DISPOSITION_SHA256',
    'root_disposition_path':str(C/'hol-completed-audit-portable-outer-root-disposition-v1.json'),
    'source':outer,'exact_dispatch_guard':dispatch,'actual_execution':False,'proof_acceptance':False,'full_port_complete':False})
guard=next(r for r in source_refs if r['path'].endswith('/guard-hol-remaining100-completed-audit-v3.py'))
runner=next(r for r in source_refs if r['path'].endswith('/linux_job.py'))
absence=next(r for r in source_refs if r['path'].endswith('/post-terminal-absence.json'))
baseline_peer=ref(C/'hol-completed-audit-failure-preservation-independent-source-review-v1.json','faaf6b093ca7a63431eaedf572021ca50f580660cea43433952d8643313978f7')
peer_path=str(C/'hol-completed-audit-portable-independent-source-review-v1.json')
pins={r['path']:r['sha256']for r in(outer,recipe,worker,guard,runner,absence,baseline_peer)};pins[peer_path]='OUTER_PEER_REVIEW_SHA256'
disposition=save(HERE/'root-disposition-template.json',{
    'schema':'hol_completed_audit_portable_outer_root_disposition_v1','issuer':'root','issued_utc':'ROOT_ACTIVATION_UTC',
    'source_review_passed':True,'blocking_findings':[],'checked_files':pins,
    'independent_source_review':{'path':peer_path,'sha256':'OUTER_PEER_REVIEW_SHA256'},
    'one_shot':True,'serial_slot_assigned':True,'no_intervening_actual_jobs_since_pinned_absence':True,
    'proof_acceptance':False,'full_port_complete':False})
candidate=save(C/'hol-completed-audit-portable-source-v1.json',{
    'schema':'hol_completed_audit_portable_source_candidate_v1','status':'source_only_pending_independent_and_root_review',
    'worker':worker,'outer':outer,'recipe':recipe,'command_template':command,'root_disposition_template':disposition,
    'whole_archive_descriptor_only':source_inputs['archive_descriptor_only'],
    'retained_runtime_metadata_pins':runtime_metadata,'selected_inventory_paths_are_labels_only':True,
    'members':829,'files':824,'file_bytes':584901048,'part_sizes':[50331648,50331648,32095768],
    'part_ceiling_bytes':64*2**20,'finite_runner_input_files':19,'prior_groups':232,'known_control_pids':12,
    'full_verification':['exact compressed whole hash/size before and after','all tar member names/types/metadata/PAX and payload hashes',
        'continuous tar header offsets and complete membership','entire single gzip CRC/EOF/no trailing data',
        '2048 terminal zero padding bytes','three bounded exclusive parts','full reread ordered concatenation SHA/size',
        'original whole and retained metadata remain unchanged'],
    'fixed_policy':{'rss_cap_bytes':2*2**30,'timeout_seconds':180,'reserve_bytes':7*2**30,'lock':'/workspace/.proof-linux/proof.lock'},
    'outer_baseline_source_sha256':'23de548f64a0c72a82923ef34e791357dee60995846510821363dfa67e56e584',
    'outer_identical_function_asts':11,'outer_changed_function_asts':['validate_disposition','validate_retained_absence','fresh_absence','main'],
    'outer_delta_scope':'Fixed source/path/hash/schema literals, finite input census and232-group/12-PID scope only; exact-buffer/terminal/receipt behavior unchanged.',
    'author_pure_tests':{'worker':51,'outer':66,'total':117,'positive':22,'refusal':95,'all_passed':True},
    'actual_activation':None,'actual_archive_payload_review':None,'actual_parts':None,'actual_terminal':None,
    'actual_archive_payload_read_during_source_work':False,'actual_job_started':False,
    'execution_authorization':False,'usable_as_origin':False,'proof_acceptance':False,'full_port_complete':False})
# Only this known new source packet is enumerated. No inventory path or archive descriptor is followed.
files=set(p for p in HERE.iterdir()if p.is_file())
files|={Path(r['path'])for r in source_refs+metadata_refs+[baseline_peer,candidate]}
assert all(p.is_relative_to(ROOT)for p in files)
assert all(p.name!='whole-failed-audit-generation.tar.gz'for p in files)
manifest=save(HERE/'manifest.json',{'schema':'hol_completed_audit_portable_source_manifest_v1',
    'files':{str(p.relative_to(ROOT)):ref(p)for p in sorted(files)},'member_count':len(files),
    'archive_payload_read':False,'proof_acceptance':False,'full_port_complete':False})
freeze=save(HERE/'freeze.json',{'schema':'hol_completed_audit_portable_source_freeze_v1',
    'candidate':candidate,'manifest':manifest,'worker':worker,'outer':outer,'recipe':recipe,
    'actual_execution':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'candidate':candidate['sha256'],'manifest':manifest['sha256'],'freeze':freeze['sha256'],
                  'command':command['sha256'],'members':len(files),'pure_tests':117,'actual_archive_read':False}))
