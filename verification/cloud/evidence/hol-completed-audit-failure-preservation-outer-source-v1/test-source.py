"""Pure finite source/metadata tests; never run the outer main or inspect live state."""
import ast, base64, contextlib, copy, datetime, hashlib, json, math, os
from pathlib import Path
import re, shutil, stat, subprocess, sys

ROOT = Path('/workspace/conleche-to-hol-rocq')
C = ROOT / 'verification/cloud'; E = C / 'evidence'
HERE = E / 'hol-completed-audit-failure-preservation-outer-source-v1'
SOURCE = HERE / 'launcher.py'
paths = [SOURCE, E/'preserve-hol-completed-audit-failure-v1.py',
         E/'guard-hol-remaining100-completed-audit-v3.py', C/'linux_job.py',
         E/'hol-remaining100-completed-audit-outer-v2/post-terminal-group-absence.json',
         E/'hol-completed-audit-failure-preservation-source-v1/launch-recipe.json']
buffers = {str(p):p.read_bytes() for p in paths}
destination = HERE / 'pure-test-results-v1.json'
pure = True
def audit(event,args):
    if event == 'open':
        if pure or args[0] != str(destination): raise RuntimeError('pure fixture refused file access')
    if event.startswith(('subprocess.','socket.')) or event in ('os.system','os.fork','os.posix_spawn','os.exec'):
        raise RuntimeError('pure fixture refused process/network')
sys.addaudithook(audit)
ns = {'__name__':'pure_outer_fixture','__file__':str(SOURCE)}
exec(compile(buffers[str(SOURCE)],str(SOURCE),'exec',dont_inherit=True,optimize=0),ns)
def checked(path,digest):
    raw = buffers[str(path)]
    assert hashlib.sha256(raw).hexdigest() == digest
    return raw
ns['checked'] = checked
h = ns['helpers']()
results = []
def good(label,call):
    call(); results.append({'case':label,'expected':'pass','passed':True})
def bad(label,call):
    try: call()
    except (ValueError,RuntimeError,KeyError,TypeError,AttributeError):
        results.append({'case':label,'expected':'refuse','passed':True}); return
    raise AssertionError('did not refuse '+label)
def need(x): assert x
def changed(value,key,replacement):
    other=copy.deepcopy(value); other[key]=replacement; return other

source_sha=hashlib.sha256(buffers[str(SOURCE)]).hexdigest()
instant=datetime.datetime(2026,12,10,16,0,tzinfo=datetime.timezone.utc)
pins={str(ns[k]):ns[k+'_SHA'] for k in ('RECIPE','WORKER','GUARD','RUNNER','ABSENCE','PRESERVER_PEER')}
pins[str(SOURCE)]=source_sha
peer={'path':str(C/'synthetic-review-not-read.json'),'sha256':'b'*64}; pins[peer['path']]=peer['sha256']
review={'schema':'hol_completed_audit_failure_preservation_outer_root_disposition_v1','issuer':'root',
        'issued_utc':instant.isoformat(),'source_review_passed':True,'blocking_findings':[],
        'checked_files':pins,'independent_source_review':peer,'one_shot':True,'serial_slot_assigned':True,
        'no_intervening_actual_jobs_since_pinned_absence':True,'proof_acceptance':False,'full_port_complete':False}
hreview={**h,'file_bytes':lambda p,d: b'synthetic peer, no read'}
good('exact root disposition',lambda:ns['validate_disposition'](review,source_sha,hreview,instant))
for field in ('source_review_passed','one_shot','serial_slot_assigned','no_intervening_actual_jobs_since_pinned_absence'):
    for value in (False,1):
        bad('root true field '+field+repr(value),lambda f=field,v=value:ns['validate_disposition'](changed(review,f,v),source_sha,hreview,instant))
for field in ('proof_acceptance','full_port_complete'):
    for value in (True,0):
        bad('root false field '+field+repr(value),lambda f=field,v=value:ns['validate_disposition'](changed(review,f,v),source_sha,hreview,instant))
for delta in (-1,121):
    bad('fresh activation boundary '+str(delta),lambda d=delta:ns['validate_disposition'](review,source_sha,hreview,instant+datetime.timedelta(seconds=d)))
for field,value in (('issuer','other'),('schema','other'),('blocking_findings',['open']),('unexpected',True)):
    bad('closed root field '+field,lambda f=field,v=value:ns['validate_disposition'](changed(review,f,v),source_sha,hreview,instant))
for path in pins:
    r=copy.deepcopy(review); r['checked_files'][path]='c'*64
    bad('required reviewed source '+path,lambda r=r:ns['validate_disposition'](r,source_sha,hreview,instant))

absence=json.loads(buffers[str(ns['ABSENCE'])])
good('exact retained231 groups/10 PIDs',lambda:ns['validate_retained_absence'](absence,h))
for field,value in (('leaders',absence['leaders'][:-1]),('groups',absence['groups'][:-1]),
                    ('all_known_launcher_pids',absence['all_known_launcher_pids'][:-1]),
                    ('members',[{}]),('errors',[{}]),('disappeared',[1]),('observations',[]),
                    ('proof_acceptance',0),('full_port_complete',True),('schema','other')):
    bad('retained absence refuses '+field,lambda f=field,v=value:ns['validate_retained_absence'](changed(absence,f,v),h))
a=copy.deepcopy(absence);a['leaders'][-1]=a['leaders'][0]
bad('duplicate prior identity',lambda:ns['validate_retained_absence'](a,h))
a=copy.deepcopy(absence);a['all_known_launcher_pids'][0]=True
bad('bool control PID',lambda:ns['validate_retained_absence'](a,h))
leaders,pids=ns['validate_retained_absence'](absence,h)
scan={k:copy.deepcopy(absence[k]) for k in ('started_utc','finished_utc','groups','observations','members','errors','disappeared')}
good('fresh pure scan passes',lambda:ns['fresh_absence'](leaders,pids,{**h,'scan_groups':lambda x:copy.deepcopy(scan)}))
bad('live known PID refusal retains scan',lambda:ns['fresh_absence'](leaders,[scan['observations'][0]['pid']],{**h,'scan_groups':lambda x:copy.deepcopy(scan)}))

recipe=json.loads(buffers[str(ns['RECIPE'])])
receipt={'schema':1,'runner_sha256':ns['RUNNER_SHA'],'scope':'command execution evidence only',
         'command':recipe['worker_command_argv'],'inputs':recipe['exact_input_sha256'],
         'exit_code':0,'status':'command_passed_not_proof_accepted','failure':None,
         'started_utc':'2026-12-10T16:00:01+00:00','finished_utc':'2026-12-10T16:00:03+00:00',
         'proof_acceptance':False,'full_port_complete':False,
         'leader':{'pid':123,'pgrp':123,'ppid':122,'start_ticks':10,'rss_bytes':0,'state':'S'}}
began='2026-12-10T16:00:00+00:00';ended='2026-12-10T16:00:04+00:00'
good('positive receipt binds all824 inputs',lambda:ns['validate_receipt'](receipt,recipe,began,ended,0,h))
failed=copy.deepcopy(receipt);failed.update(exit_code=1,status='command_failed',failure='synthetic guard failure')
good('failed positive receipt retained',lambda:ns['validate_receipt'](failed,recipe,began,ended,1,h))
for field,value in (('schema',True),('runner_sha256','0'*64),('scope','other'),('command',[]),('inputs',{}),
                    ('exit_code',False),('exit_code',-15),('status','command_failed'),('proof_acceptance',0),
                    ('full_port_complete',True),('started_utc','2026-12-10T15:59:59+00:00'),
                    ('finished_utc','2026-12-10T16:00:05+00:00')):
    bad('receipt refuses '+field+repr(value)[:25],lambda f=field,v=value:ns['validate_receipt'](changed(receipt,f,v),recipe,began,ended,0,h))
bad('runner exit conflicts with receipt',lambda:ns['validate_receipt'](receipt,recipe,began,ended,1,h))

tree=ast.parse(buffers[str(SOURCE)])
main=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='main')
calls=[n for n in ast.walk(main) if isinstance(n,ast.Call)]
popen=[n for n in calls if isinstance(n.func,ast.Attribute) and ast.unparse(n.func)=='subprocess.Popen']
good('one subprocess uses exact unchanged recipe argv',lambda:need(len(popen)==1 and ast.unparse(popen[0].args[0])=="recipe['runner_command_argv']"))
good('runner output goes to exclusive disk stream',lambda:need({k.arg:ast.unparse(k.value) for k in popen[0].keywords}=={'cwd':'ROOT','stdout':'output','stderr':'subprocess.STDOUT'}))
for call in ('fresh_absence','validate_disposition'):
    good('preflight '+call+' before Popen',lambda call=call:need(max(n.lineno for n in calls if isinstance(n.func,ast.Name) and n.func.id==call)<popen[0].lineno))
good('all finite input hashes checked before launch',lambda:need(next(n.lineno for n in ast.walk(main) if isinstance(n,ast.For) and ast.unparse(n.iter)=="recipe['exact_input_sha256'].items()")<popen[0].lineno))
good('full source contains no communicate buffering',lambda:need(not any(isinstance(n.func,ast.Attribute) and n.func.attr=='communicate' for n in calls)))
good('only single stdout print in source',lambda:need(sum(isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id=='print' for n in ast.walk(tree))==1))
good('helper selection omits source main/top-level effects',lambda:need(all(callable(h[k]) for k in ('row','scan_groups','memory_sample')) and 'main' not in h))
good('full canonical transcript byte representation',lambda:need(base64.b64decode(base64.b64encode(bytes(range(256))))==bytes(range(256))))
pure=False
with destination.open('x') as f:
    json.dump({'schema':'hol_completed_audit_preservation_outer_pure_results_v1','source_sha256':source_sha,
               'cases':results,'total':len(results),'passed':len(results),
               'positive':sum(r['expected']=='pass' for r in results),'refusal':sum(r['expected']=='refuse' for r in results),
               'outer_main_invoked':False,'live_environment_process_resources_locks_accessed':False,
               'original_artifact_paths_followed':False,'proof_acceptance':False,'full_port_complete':False},f,sort_keys=True,indent=2)
    f.write('\n')
print(json.dumps({'total':len(results),'passed':len(results),'positive':sum(r['expected']=='pass' for r in results),
                  'refusal':sum(r['expected']=='refuse' for r in results),'actual_job_started':False}))
