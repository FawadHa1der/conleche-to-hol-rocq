"""Source-only finalization from root-supplied concrete recipe metadata.
Does not dereference the recipe input map or execute any operational source.
"""
import ast, difflib, hashlib, json, sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq'); C=R/'verification/cloud'; E=C/'evidence'
H=E/'hol-remaining100-success-portable-outer-source-v1'
P=E/'hol-remaining100-success-preservation-outer-source-v2'
B=E/'hol-remaining100-success-portable-binding-v1'
W=E/'hol-remaining100-success-portable-source-v2'
HISTORY_SHA='8fbcb5d23b069dc80a00f091356fb7d25495164e008ed3362f63d521b8196835'
WORKER_SHA='7168d6004360732d37a0f91d2bc3fab5d7e97e53816bb30b88aef0118d5ecab2'
BASE_SHA='d855a64849aa0e4280fecb3ebdb19d8458505ec44909d82154b9881e42c69949'
DRAFT_SHA='87d4c74940f3fe27d908a5792278e0c11191a9d88ee4000f3742ba3426701890'
def sha(raw): return hashlib.sha256(raw).hexdigest()
def read(path,digest=None):
    raw=path.read_bytes()
    assert digest is None or sha(raw)==digest,str(path)
    return raw
def save(path,value):
    raw=(json.dumps(value,sort_keys=True,indent=2)+'\n').encode()
    with path.open('xb')as stream: stream.write(raw)
    return sha(raw)
def ref(path):return {'path':str(path),'sha256':sha(read(path))}
def definitions(raw):
    return {n.name:ast.dump(n,include_attributes=False) for n in ast.parse(raw).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def main():
    assert len(sys.argv)==3,'root recipe SHA and exact input census required'
    recipe_sha=sys.argv[1];count=int(sys.argv[2]);assert len(recipe_sha)==64 and all(c in '0123456789abcdef'for c in recipe_sha) and count>0
    recipe_path=B/'root-concrete-recipe.json';recipe=json.loads(read(recipe_path,recipe_sha))
    assert recipe['schema']=='hol_remaining100_success_portable_concrete_recipe_v1'
    assert type(recipe['exact_input_sha256'])is dict and len(recipe['exact_input_sha256'])==count
    assert recipe['worker']=={'path':str(W/'worker.py'),'sha256':WORKER_SHA}
    assert recipe['destination']==str(E/'hol-remaining100-success-portable-parts-v1')
    assert recipe['job_evidence_root']=='/workspace/.proof-native/hol-remaining100-success-portable-jobs-v1'
    assert recipe['policy']=={'rss_cap_bytes':2*2**30,'reserve_bytes':7*2**30,'timeout_seconds':600,'sampling_seconds':0.1,'lock':'/workspace/.proof-linux/proof.lock'}
    for key in ('ready','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'):assert recipe[key]is False
    for key in ('actual_job','actual_terminal_collection','actual_root_activation','actual_fresh_absence','actual_resources','actual_portable_parts'):assert recipe[key]is None
    history=json.loads(read(B/'historical-history.json',HISTORY_SHA))
    assert history['schema']=='hol_remaining100_success_portable_historical_history_v1'and len(history)==14
    assert history['actual_live_absence_claimed']is False and len(history['leaders'])==235 and len(history['all_known_control_pids'])==18
    draft=read(H/'launcher-draft-v2.py',DRAFT_SHA).decode();source=draft
    replacements=[('RECIPE_SHA = None  # root concrete source binding pending','RECIPE_SHA = '+repr(recipe_sha)),('HISTORY_SHA = None  # root concrete historical metadata binding pending','HISTORY_SHA = '+repr(HISTORY_SHA)),('EXPECTED_INPUT_COUNT = None  # exact concrete recipe census pending','EXPECTED_INPUT_COUNT = '+str(count))]
    for before,after in replacements:assert source.count(before)==1;source=source.replace(before,after)
    ast.parse(source);assert definitions(source)==definitions(draft),'only three constant substitutions allowed'
    base=read(P/'launcher.py',BASE_SHA);old=definitions(base);new=definitions(source)
    unchanged=[name for name in old if old[name]==new[name]]
    changed=[name for name in old if old[name]!=new[name]]
    assert len(unchanged)==12 and changed==['validate_disposition','fresh_absence','main']
    assert set(new)-set(old)=={'history_reference','validate_history'}
    target=H/'launcher.py'
    with target.open('x')as stream:stream.write(source)
    loader=read(W/'exact-source-dispatch-guard.py.txt')
    with (H/'exact-source-dispatch-guard.py.txt').open('xb')as stream:stream.write(loader)
    pins={str(target):sha(source.encode()),str(recipe_path):recipe_sha,str(W/'worker.py'):WORKER_SHA,
      str(E/'guard-hol-remaining100-completed-audit-v3.py'):'78662532b88691c4624dbd4f79e421cf3078fb819d2d102100dd5e5a4738d902',
      str(C/'linux_job.py'):'d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6',
      str(E/'hol-remaining100-completed-audit-root-finalization-v1/fresh-post-peer-absence.json'):'fba615ff66ced4d80b9cae5e64be13078458e25beea8db709cb05ac146e3cb36',
      str(C/'hol-linux-math-prefix342-root-acceptance-v1.json'):'ff36862d820420ef2c448b325638b73f0e8d1809bb941b702ec783c7163f4f5b',
      str(B/'historical-history.json'):HISTORY_SHA,
      str(E/'hol-remaining100-success-preservation-root-launch-v1/root-evidence-observation.json'):'d17be4d59ae88488fadf51bd6865ce332081f605a54c3785e600f81f6865de19'}
    disposition={'schema':'hol_remaining100_success_portable_outer_root_disposition_v1','issuer':'root','issued_utc':None,'source_review_passed':False,'blocking_findings':['independent/root source review and fresh one-shot serial admission remain pending'],'checked_files':pins,'independent_source_review':None,'one_shot':False,'serial_slot_assigned':False,'no_intervening_actual_jobs_since_pinned_history':False,'proof_acceptance':False,'full_port_complete':False}
    save(H/'root-disposition-template.json',disposition)
    argv=['/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12','-I','-B','-c',loader.decode(),str(target),pins[str(target)],pins[str(target)],None]
    save(H/'outer-command-template.json',{'schema':'hol_remaining100_success_portable_outer_command_template_v1','cwd':str(R),'argv':argv,'only_null_slot':'final exact root disposition SHA256 after issuance','root_disposition_path':str(C/'hol-remaining100-success-portable-outer-root-disposition-v1.json'),'actual_command_request':None,'actual_session_id':None,'actual_terminal':None,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False})
    save(H/'conservation.json',{'schema':'hol_remaining100_success_portable_outer_conservation_v1','base':ref(P/'launcher.py'),'draft':ref(H/'launcher-draft-v2.py'),'final':ref(target),'unchanged_functions':unchanged,'changed_functions':changed,'added_functions':['history_reference','validate_history'],'final_draft_function_ASTs_identical':True,'only_final_draft_changes':['RECIPE_SHA','HISTORY_SHA','EXPECTED_INPUT_COUNT'],'concrete_input_count':count,'history_is_not_new_absence':True,'proof_acceptance':False,'full_port_complete':False})
    with (H/'outer-delta.diff').open('x')as stream:stream.write(''.join(difflib.unified_diff(base.decode().splitlines(True),source.splitlines(True),fromfile=str(P/'launcher.py'),tofile=str(target))))
    print(json.dumps({'source':str(target),'source_sha256':pins[str(target)],'recipe_sha256':recipe_sha,'expected_input_count':count,'unchanged_functions':len(unchanged),'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}))
if __name__=='__main__':main()
