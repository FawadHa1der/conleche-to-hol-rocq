"""Prepare an inert exact recipe and narrow outer delta; no archive payload reads."""
from pathlib import Path
import ast,difflib,hashlib,json
ROOT=Path('/workspace/conleche-to-hol-rocq');C=ROOT/'verification/cloud';E=C/'evidence'
HERE=E/'hol-completed-audit-portable-source-v1';OLD=E/'hol-completed-audit-failure-preservation-outer-source-v1'
PRESERVATION=E/'hol-completed-audit-failure-preservation-source-v1'
def descriptor(path,expected=None):
    raw=path.read_bytes();digest=hashlib.sha256(raw).hexdigest();assert expected is None or digest==expected
    return {'path':str(path),'sha256':digest,'bytes':len(raw)}
def save(name,value):
    with(HERE/name).open('x')as f:json.dump(value,f,sort_keys=True,indent=2,allow_nan=False);f.write('\n')
    return descriptor(HERE/name)
worker=descriptor(HERE/'worker.py','a48ae1efc6c9c02fe1b018c3b6be504fe341232b3b53fabade418aa40ae09385')
namespace={'__name__':'retained_source_definitions','__file__':worker['path']}
exec(compile((HERE/'worker.py').read_bytes(),worker['path'],'exec',dont_inherit=True,optimize=0),namespace)
inputs=dict(namespace['PINS'])
for path,digest in inputs.items():descriptor(Path(path),digest)
# The archive remains a supplied path/hash label, not a source-time read.
inputs[str(namespace['ARCHIVE'])]=namespace['ARCHIVE_SHA']
absence=E/'hol-completed-audit-failure-preservation-root-launch-v1/post-terminal-absence.json'
absence_ref=descriptor(absence,'0524883ab59402f0b05ec1f93f54e8099af3f8b14b738f93edc54f3bc9f9dbf2')
runner=descriptor(C/'linux_job.py','d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6')
base=descriptor(OLD/'launcher.py','23de548f64a0c72a82923ef34e791357dee60995846510821363dfa67e56e584')
guard=descriptor(E/'guard-hol-remaining100-completed-audit-v3.py','78662532b88691c4624dbd4f79e421cf3078fb819d2d102100dd5e5a4738d902')
plan=json.loads((PRESERVATION/'extra-controls.json').read_bytes())
dispatch=descriptor(PRESERVATION/'exact-source-dispatch-guard.py.txt',plan['extra_controls'][str(PRESERVATION/'exact-source-dispatch-guard.py.txt')])
refs=[worker,runner,base,guard,absence_ref,dispatch,*[descriptor(p)for p in
      (HERE/'worker-body.py.txt',HERE/'prepare-worker.py',HERE/'inherited-helper-asts.json',HERE/'test-worker.py',
       HERE/'pure-worker-results-v1.json',Path(__file__),C/'HOL_COMPLETED_AUDIT_PORTABLE_SOURCE_V1.md')]]
for ref in refs:inputs[ref['path']]=ref['sha256']
python='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'
dispatch_text=(PRESERVATION/'exact-source-dispatch-guard.py.txt').read_text()
worker_command=[python,'-I','-B','-c',dispatch_text,worker['path'],worker['sha256']]
dest=namespace['OUT'];jobs='/workspace/.proof-native/hol-completed-audit-portable-jobs-v1'
outputs=[str(dest/('whole-failed-audit-generation.tar.gz.part-'+str(i).zfill(3)))for i in range(3)]
outputs += [str(dest/n)for n in('independent-verification.json','parts-manifest.json')]
command=[python,'-I','-B','-c',dispatch_text,runner['path'],runner['sha256'],'--cwd',str(ROOT),'--evidence',jobs,
         '--timeout','180','--rss-gib','2','--reserve-gib','7','--lock','/workspace/.proof-linux/proof.lock']
for p in sorted(inputs):command+=['--input',p]
for p in outputs:command+=['--output',p]
command+=['--',*worker_command]
recipe=save('launch-recipe.json',{'schema':'hol_completed_audit_portable_inert_recipe_v1','worker':worker,'runner':runner,
    'worker_command_argv':worker_command,'runner_command_argv':command,'exact_input_sha256':inputs,
    'expected_output_paths':outputs,'job_evidence_root':jobs,'destination':str(dest),
    'policy':{'rss_cap_bytes':2*2**30,'timeout_seconds':180,'reserve_bytes':7*2**30,'sampling_seconds':0.1,'lock':'/workspace/.proof-linux/proof.lock'},
    'minimum_headroom_bytes':9*2**30,'minimum_free_disk_bytes':2*2**30,
    'whole_archive_payload_read_during_source_preparation':False,'actual_job_started':False,'execution_authorization':False,
    'proof_acceptance':False,'full_port_complete':False})
old=(OLD/'launcher.py').read_text();new=old
replacements={
 "HERE = E / 'hol-completed-audit-failure-preservation-outer-source-v1'":"HERE = E / 'hol-completed-audit-portable-source-v1'",
 "OUT = E / 'hol-completed-audit-failure-preservation-outer-v1'":"OUT = E / 'hol-completed-audit-portable-outer-v1'",
 "REVIEW = C / 'hol-completed-audit-failure-preservation-outer-root-disposition-v1.json'":"REVIEW = C / 'hol-completed-audit-portable-outer-root-disposition-v1.json'",
 "RECIPE = E / 'hol-completed-audit-failure-preservation-source-v1/launch-recipe.json'":"RECIPE = HERE / 'launch-recipe.json'",
 "RECIPE_SHA = '788d47c9663fd9296daaa75315375033a2fd76e71cc3a46f41a91e3e10972281'":"RECIPE_SHA = '"+recipe['sha256']+"'",
 "WORKER = E / 'preserve-hol-completed-audit-failure-v1.py'":"WORKER = HERE / 'worker.py'",
 "WORKER_SHA = 'd5805c077661073e08779e726f5afc00bff6d9a0c89aecf660be81278397096f'":"WORKER_SHA = '"+worker['sha256']+"'",
 "ABSENCE = E / 'hol-remaining100-completed-audit-outer-v2/post-terminal-group-absence.json'":"ABSENCE = E / 'hol-completed-audit-failure-preservation-root-launch-v1/post-terminal-absence.json'",
 "ABSENCE_SHA = 'f72df05abd98350b520b1966655d4b2abf9ebe42dbd78845c2c33e623193d9ad'":"ABSENCE_SHA = '"+absence_ref['sha256']+"'",
 "'hol_completed_audit_failure_preservation_outer_root_disposition_v1'":"'hol_completed_audit_portable_outer_root_disposition_v1'",
 "'hol_completed_audit_failed_root_absence_v1'":"'hol_completed_audit_failure_preservation_root_absence_v1'",
 "'hol_completed_audit_failure_preservation_fresh_absence_v1'":"'hol_completed_audit_portable_fresh_absence_v1'",
 "'hol_completed_audit_failure_preservation_outer_launch_start_v1'":"'hol_completed_audit_portable_outer_launch_start_v1'",
 "'hol_completed_audit_failure_preservation_runner_start_v1'":"'hol_completed_audit_portable_runner_start_v1'",
 "'hol_completed_audit_failure_preservation_outer_outcome_v1'":"'hol_completed_audit_portable_outer_outcome_v1'",
 "len(leaders) == 231":"len(leaders) == 232",
 "for r in leaders}) == 231":"for r in leaders}) == 232",
 "len(pids) == len(set(pids)) == 10":"len(pids) == len(set(pids)) == 12",
 "len(recipe['exact_input_sha256']) == 824":"len(recipe['exact_input_sha256']) == "+str(len(inputs)),
}
for a,b in replacements.items():assert a in new,a;new=new.replace(a,b)
with(HERE/'launcher.py').open('x')as f:f.write(new)
with(HERE/'outer-delta.diff').open('x')as f:f.write(''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile=base['path'],tofile=str(HERE/'launcher.py'))))
oldtree=ast.parse(old);newtree=ast.parse(new)
oldfuncs={n.name:ast.dump(n,include_attributes=False)for n in oldtree.body if isinstance(n,ast.FunctionDef)}
newfuncs={n.name:ast.dump(n,include_attributes=False)for n in newtree.body if isinstance(n,ast.FunctionDef)}
same=[n for n in oldfuncs if oldfuncs[n]==newfuncs[n]];changed=[n for n in oldfuncs if oldfuncs[n]!=newfuncs[n]]
assert set(changed)=={'validate_disposition','validate_retained_absence','fresh_absence','main'}
save('outer-source-conservation.json',{'baseline':base,'source':descriptor(HERE/'launcher.py'),
    'identical_function_asts':same,'changed_function_asts':changed,'exact_literal_replacements':replacements,
    'recipe_command_changed_by_outer':False,'actual_execution':False})
test=(OLD/'test-source.py').read_text()
test=test.replace("E / 'hol-completed-audit-failure-preservation-outer-source-v1'","E / 'hol-completed-audit-portable-source-v1'")
test=test.replace("E/'preserve-hol-completed-audit-failure-v1.py'","HERE/'worker.py'")
test=test.replace("E/'hol-remaining100-completed-audit-outer-v2/post-terminal-group-absence.json'","E/'hol-completed-audit-failure-preservation-root-launch-v1/post-terminal-absence.json'")
test=test.replace("E/'hol-completed-audit-failure-preservation-source-v1/launch-recipe.json'","HERE/'launch-recipe.json'")
test=test.replace("'hol_completed_audit_failure_preservation_outer_root_disposition_v1'","'hol_completed_audit_portable_outer_root_disposition_v1'")
test=test.replace("'pure-test-results-v1.json'","'pure-outer-results-v1.json'")
test=test.replace('exact retained231 groups/10 PIDs','exact retained232 groups/12 PIDs').replace('positive receipt binds all824 inputs','positive receipt binds all'+str(len(inputs))+' inputs')
with(HERE/'test-outer.py').open('x')as f:f.write(test)
save('source-input-pins.json',{'sources':refs,'permitted_runtime_metadata':namespace['PINS'],
     'archive_descriptor_only':{'path':str(namespace['ARCHIVE']),'sha256':namespace['ARCHIVE_SHA'],'bytes':namespace['ARCHIVE_BYTES']},
     'input_count':len(inputs),'actual_archive_payload_read':False})
print(json.dumps({'worker':worker['sha256'],'recipe':recipe['sha256'],'outer':descriptor(HERE/'launcher.py')['sha256'],
                  'input_count':len(inputs),'identical_outer_functions':len(same),'changed_outer_functions':changed,'actual_archive_payload_read':False}))
