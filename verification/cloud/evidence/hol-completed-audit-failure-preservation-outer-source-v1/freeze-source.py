"""Freeze finite repository source only; never inspect live state or original artifacts."""
from pathlib import Path
import ast, hashlib, json

ROOT=Path('/workspace/conleche-to-hol-rocq');C=ROOT/'verification/cloud';E=C/'evidence'
HERE=E/'hol-completed-audit-failure-preservation-outer-source-v1'
OLD=E/'hol-completed-audit-failure-preservation-source-v1'
SOURCE=HERE/'launcher.py'
def descriptor(p,expected=None):
    b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert expected is None or d==expected
    return {'path':str(p),'sha256':d,'bytes':len(b)}
def save(p,v):
    with p.open('x')as f:json.dump(v,f,sort_keys=True,indent=2,allow_nan=False);f.write('\n')
    return descriptor(p)
source=descriptor(SOURCE)
recipe=descriptor(OLD/'launch-recipe.json','788d47c9663fd9296daaa75315375033a2fd76e71cc3a46f41a91e3e10972281')
worker=descriptor(E/'preserve-hol-completed-audit-failure-v1.py','d5805c077661073e08779e726f5afc00bff6d9a0c89aecf660be81278397096f')
guard=descriptor(E/'guard-hol-remaining100-completed-audit-v3.py','78662532b88691c4624dbd4f79e421cf3078fb819d2d102100dd5e5a4738d902')
runner=descriptor(C/'linux_job.py','d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6')
absence=descriptor(E/'hol-remaining100-completed-audit-outer-v2/post-terminal-group-absence.json','f72df05abd98350b520b1966655d4b2abf9ebe42dbd78845c2c33e623193d9ad')
peer=descriptor(C/'hol-completed-audit-failure-preservation-independent-source-review-v1.json','faaf6b093ca7a63431eaedf572021ca50f580660cea43433952d8643313978f7')
plan=json.loads((OLD/'extra-controls.json').read_bytes())
dispatch=descriptor(OLD/'exact-source-dispatch-guard.py.txt',plan['extra_controls'][str(OLD/'exact-source-dispatch-guard.py.txt')])
dispatch_text=(OLD/'exact-source-dispatch-guard.py.txt').read_text()
checks=json.loads((HERE/'pure-test-results-v1.json').read_bytes())
assert checks['source_sha256']==source['sha256']and checks['passed']==checks['total']==66
assert json.loads((HERE/'exact-pure-test-collection-v1.json').read_bytes())['tool_result']['exit_code']==0
selected={worker['path']:('need','same','strict_json','lexical','ancestors','stat_identity','opened','row','file_bytes'),
          guard['path']:('require','integer','leader','identity_key','parse_observation','GroupScanRefusal','parse_fresh_proc_stat','scan_groups','utc','timestamp'),
          runner['path']:('memory_sample',)}
helper_rows=[]
for path,names in selected.items():
    tree=ast.parse(Path(path).read_bytes())
    for name in names:
        found=[n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))and n.name==name];assert len(found)==1
        helper_rows.append({'source':path,'name':name,'ast_sha256':hashlib.sha256(ast.dump(found[0],include_attributes=False).encode()).hexdigest()})
ast_ref=save(HERE/'selected-helper-asts.json',{'schema':'failed_audit_preservation_outer_selected_ast_v1','definitions':helper_rows,'count':20,'top_level_or_main_executed':False})
python='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'
command=[python,'-I','-B','-c',dispatch_text,source['path'],source['sha256'],source['sha256'],'ROOT_DISPOSITION_SHA256']
command_ref=save(HERE/'outer-command-template.json',{'schema':'failed_audit_preservation_outer_command_template_v1',
    'argv':command,'cwd':str(ROOT),'only_placeholder':'ROOT_DISPOSITION_SHA256',
    'root_disposition_path':str(C/'hol-completed-audit-failure-preservation-outer-root-disposition-v1.json'),
    'source':source,'exact_dispatch_guard':dispatch,'actual_execution':False,'proof_acceptance':False,'full_port_complete':False})
outer_peer=str(C/'hol-completed-audit-failure-preservation-outer-independent-source-review-v1.json')
pins={r['path']:r['sha256']for r in(source,recipe,worker,guard,runner,absence,peer)}
pins[outer_peer]='OUTER_PEER_REVIEW_SHA256'
disposition=save(HERE/'root-disposition-template.json',{
    'schema':'hol_completed_audit_failure_preservation_outer_root_disposition_v1','issuer':'root',
    'issued_utc':'ROOT_ACTIVATION_UTC','source_review_passed':True,'blocking_findings':[],
    'checked_files':pins,'independent_source_review':{'path':outer_peer,'sha256':'OUTER_PEER_REVIEW_SHA256'},
    'one_shot':True,'serial_slot_assigned':True,'no_intervening_actual_jobs_since_pinned_absence':True,
    'proof_acceptance':False,'full_port_complete':False})
candidate=save(C/'hol-completed-audit-failure-preservation-outer-source-v1.json',{
    'schema':'hol_completed_audit_failure_preservation_outer_source_candidate_v1',
    'status':'source_only_pending_independent_and_root_review','source':source,'recipe':recipe,
    'worker':worker,'guard':guard,'runner':runner,'retained_absence':absence,'worker_peer_review':peer,
    'command_template':command_ref,'root_disposition_template':disposition,'selected_helper_asts':ast_ref,
    'unchanged_recipe_argv':True,'finite_input_count':824,'prior_group_count':231,'known_control_pid_count':10,
    'minimum_headroom_bytes':9*2**30,'minimum_free_disk_bytes':2*2**30,
    'runner_policy_unchanged':{'rss_cap_bytes':2*2**30,'timeout_seconds':180,'reserve_bytes':7*2**30,'lock':'/workspace/.proof-linux/proof.lock'},
    'fresh_output_directory':str(E/'hol-completed-audit-failure-preservation-outer-v1'),
    'later_job_contract':{'single_terminal_json_equals_persisted_outcome':True,'full_transcript_base64':True,
        'start_launcher_pid':True,'runner_pid_identity':True,'positive_validated_receipt_references_required':True,
        'zero_receipt_or_unknown_child_requires_successor':True,'root_must_collect_original_write_stdin_terminal':True},
    'pure_fixtures':{'total':66,'positive':14,'refusal':52,'passed':66,'main_invoked':False},
    'actual_root_disposition':None,'actual_terminal':None,'actual_resources':None,'actual_absence':None,
    'actual_archive':None,'actual_preservation_job_started':False,'execution_authorization':False,
    'proof_acceptance':False,'full_port_complete':False})
files=[SOURCE,HERE/'test-source.py',HERE/'pure-test-results-v1.json',HERE/'exact-pure-test-collection-v1.json',
       Path(__file__),C/'HOL_COMPLETED_AUDIT_FAILURE_PRESERVATION_OUTER_SOURCE_V1.md',
       *(Path(r['path'])for r in(recipe,worker,guard,runner,absence,peer,dispatch,ast_ref,command_ref,disposition,candidate)),
       OLD/'extra-controls.json']
manifest=save(HERE/'manifest.json',{'schema':'hol_completed_audit_preservation_outer_source_manifest_v1',
    'files':{str(p.relative_to(ROOT)):descriptor(p)for p in sorted(set(files))},'source_only':True,
    'original_artifact_paths_followed':False,'proof_acceptance':False,'full_port_complete':False})
freeze=save(HERE/'freeze.json',{'schema':'hol_completed_audit_preservation_outer_source_freeze_v1',
    'candidate':candidate,'manifest':manifest,'source':source,'actual_execution':False,
    'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'source':source['sha256'],'candidate':candidate['sha256'],'manifest':manifest['sha256'],
                  'freeze':freeze['sha256'],'command':command_ref['sha256'],'members':len(set(files)),'actual_execution':False}))
