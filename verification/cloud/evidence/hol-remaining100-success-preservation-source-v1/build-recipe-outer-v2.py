"""Deterministic source assembly only. Does not invoke the worker, outer, runner or scanner."""
import ast,hashlib,json
from pathlib import Path
ROOT=Path('/workspace/conleche-to-hol-rocq');C=ROOT/'verification/cloud';E=C/'evidence'
HERE=E/'hol-remaining100-success-preservation-source-v1';I=E/'hol-remaining100-success-preservation-inventory-v1'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save(p,v):
 data=json.dumps(v,sort_keys=True,indent=2)+'\n'
 if p.exists(): assert p.read_text()==data;return
 with p.open('x') as f:f.write(data)
old_recipe=E/'hol-completed-audit-failure-preservation-source-v1/launch-recipe.json'
assert sha(old_recipe)=='788d47c9663fd9296daaa75315375033a2fd76e71cc3a46f41a91e3e10972281'
old=json.loads(old_recipe.read_bytes());loader=old['runner_command_argv'][4]
assert (HERE/'exact-source-dispatch-guard.py.txt').read_text()==loader
plan=json.loads((HERE/'extra-controls.json').read_bytes());inv=json.loads((I/'inventory.json').read_bytes())
pins={x['path']:x['sha256'] for x in inv.values() if x['kind']=='file'}
pins.update(plan['extra_controls']);pins[str(HERE/'extra-controls.json')]=sha(HERE/'extra-controls.json')
worker=HERE/'worker.py';runner=C/'linux_job.py';dest=Path(plan['destination'])
assert sha(runner)=='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'
python=old['python']['path'];job=Path('/workspace/.proof-native/hol-remaining100-success-preservation-jobs-v1')
worker_argv=[python,'-I','-B','-c',loader,str(worker),sha(worker),sha(HERE/'extra-controls.json')]
outputs=[str(dest/n) for n in ('whole-successful-producer-and-auditor.tar.gz','inventory-before.json','inventory-after.json','archive-manifest.json')]
argv=[python,'-I','-B','-c',loader,str(runner),sha(runner),'--cwd',str(ROOT),'--evidence',str(job),
      '--timeout','600','--rss-gib','2','--reserve-gib','7','--lock','/workspace/.proof-linux/proof.lock']
for p in sorted(pins):argv.extend(['--input',p])
for p in outputs:argv.extend(['--output',p])
argv+=['--',*worker_argv]
recipe={'schema':'hol_remaining100_success_preservation_inert_recipe_v1','worker':{'path':str(worker),'sha256':sha(worker)},
 'runner':{'path':str(runner),'sha256':sha(runner)},'python':old['python'],'source_controls':{'path':str(HERE/'extra-controls.json'),'sha256':sha(HERE/'extra-controls.json')},
 'worker_command_argv':worker_argv,'runner_command_argv':argv,'exact_input_sha256':dict(sorted(pins.items())),
 'expected_output_paths':outputs,'job_evidence_root':str(job),'destination':str(dest),'policy':plan['policy'],
 'minimum_headroom_bytes':9*2**30,'minimum_free_disk_bytes':4*2**30,'later_history_role':'ordinary_proof_or_audit',
 'scope':'byte preservation and full readback; no mathematical execution or acceptance',
 'ready':False,'execution_authorization':False,'actual_job_started':False,'actual_root_activation':None,
 'actual_fresh_absence':None,'actual_resources':None,'actual_archive':None,'actual_terminal_collection':None,
 'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
save(HERE/'launch-recipe.json',recipe)
old_outer=E/'hol-completed-audit-portable-source-v1/launcher.py'
assert sha(old_outer)=='a1a9dcd6ef01efa5da2b0b25c512cdbb4124c6a5f922f7f8c8f5f1ffae88df66'
source=old_outer.read_text()
replacements={
 'Source-only outer collection for the exact reviewed failed-audit preserver recipe.':'Source-only outer collection for exact successful producer/auditor byte preservation.',
 'hol-completed-audit-portable-source-v1':'hol-remaining100-success-preservation-source-v1',
 'hol-completed-audit-portable-outer-v1':'hol-remaining100-success-preservation-outer-v1',
 'hol-completed-audit-portable-outer-root-disposition-v1.json':'hol-remaining100-success-preservation-outer-root-disposition-v1.json',
 '56f2934e28d10f3f3d17378f12a5f1d027712cdd1acc6187ed67e740e11c805f':sha(HERE/'launch-recipe.json'),
 'a48ae1efc6c9c02fe1b018c3b6be504fe341232b3b53fabade418aa40ae09385':sha(worker),
 'hol-completed-audit-failure-preservation-root-launch-v1/post-terminal-absence.json':'hol-remaining100-completed-audit-root-finalization-v1/fresh-post-peer-absence.json',
 '0524883ab59402f0b05ec1f93f54e8099af3f8b14b738f93edc54f3bc9f9dbf2':'fba615ff66ced4d80b9cae5e64be13078458e25beea8db709cb05ac146e3cb36',
 'hol-completed-audit-failure-preservation-independent-source-review-v1.json':'hol-linux-math-prefix342-root-acceptance-v1.json',
 'faaf6b093ca7a63431eaedf572021ca50f580660cea43433952d8643313978f7':'ff36862d820420ef2c448b325638b73f0e8d1809bb941b702ec783c7163f4f5b',
 'PRESERVER_PEER':'ROOT_ACCEPTANCE',
 'hol_completed_audit_portable':'hol_remaining100_success_preservation',
 'hol_completed_audit_failure_preservation_root_absence_v1':'hol_remaining100_completed_audit_root_absence_v3',
 '== 232':'== 234','== 12':'== 16',
 "len(recipe['exact_input_sha256']) == 19": "len(recipe['exact_input_sha256']) == "+str(len(pins)),
 "'minimum_free_disk_bytes':2*2**30":"'minimum_free_disk_bytes':4*2**30",
 'disk.free >= 2*2**30':'disk.free >= 4*2**30',
 'launcher_process_identity':'launcher_identity','runner_process_identity':'runner_identity',
 'value.update(parent_pid=int(fields[1]), session=int(fields[3]))':'value.update(ppid=int(fields[1]), session=int(fields[3]))',
 "identity['parent_pid']":"identity['ppid']",
 }
for a,b in replacements.items():
 assert a in source,a
 source=source.replace(a,b)
source=source.replace("h['file_bytes'](Path(peer['path']), peer['sha256'])", """peer_value=h['strict_json'](h['file_bytes'](Path(peer['path']),peer['sha256']))
    require(peer_value['source_review_passed'] is True and peer_value['blocking_findings']==[]
            and peer_value['proof_acceptance'] is False and peer_value['full_port_complete'] is False,
            'independent source review not clear')""")
source=source.replace("require(value['status'] == report['status']", "require(value['leader']['ppid']==runner_control_pid, 'receipt leader parent must equal recorded runner')\n    require(value['status'] == report['status']")
source=source.replace('def collect_receipt(raw, recipe, started, ended, code, h):','def collect_receipt(raw, recipe, started, ended, code, h, runner_control_pid):')
source=source.replace('collect_receipt(raw, recipe, started, utc(), runner_code, h)','collect_receipt(raw, recipe, started, utc(), runner_code, h, runner.pid)')
source=source.replace('runner = None; runner_code = None; error = None; receipt_refs = []; scan = None',
 'runner = None; runner_code = None; error = None; receipt_refs = []; scan = None; runner_identity = None\n    launcher_identity = process_identity(os.getpid(), h)')
source=source.replace("'started_utc':started,'launcher_pid':os.getpid(),'launcher_identity':process_identity(os.getpid(),h),",
 "'started_utc':started,'recorded_utc':utc(),'launcher_pid':os.getpid(),'launcher_identity':launcher_identity,")
source=source.replace('identity = process_identity(runner.pid, h)','identity = process_identity(runner.pid, h); runner_identity = identity')
source=source.replace("'started_utc':started,'finished_utc':utc(),'launcher_pid':os.getpid(),\n        'runner_pid':None if runner is None else runner.pid,'runner_exit_code':runner_code,",
 "'started_utc':started,'finished_utc':utc(),'launcher_pid':os.getpid(),'launcher_identity':launcher_identity,\n        'runner_exit_code':runner_code,")
source=source.replace("save('outer-outcome.json', outcome)", """outcome['control_pids']=[os.getpid()]
    if runner is not None:
        outcome['runner_pid']=runner.pid
        outcome['control_pids'].append(runner.pid)
        if runner_identity is not None: outcome['runner_identity']=runner_identity
    outcome['later_history_role']='ordinary_proof_or_audit'
    outcome['scope']='byte preservation and full readback; no compiler or mathematical acceptance'
    outcome['compiler_launch_authorized']=False
    save('outer-outcome.json', outcome)""")
ast.parse(source)
with (HERE/'launcher.py').open('x') as f:f.write(source)
print(json.dumps({'recipe_sha256':sha(HERE/'launch-recipe.json'),'outer_sha256':sha(HERE/'launcher.py'),
                  'exact_input_count':len(pins),'no_actual_job_executed':True},sort_keys=True))
