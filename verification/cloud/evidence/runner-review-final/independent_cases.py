"""Independent synthetic resource-monitor regressions; no proof tools run."""
import importlib.util, json, pathlib, sys, tempfile, shutil
from unittest.mock import patch
ROOT = pathlib.Path(__file__).resolve().parents[4]
spec = importlib.util.spec_from_file_location('linux_job', ROOT/'verification/cloud/linux_job.py')
job=importlib.util.module_from_spec(spec);spec.loader.exec_module(job)
HERE=pathlib.Path(__file__).resolve().parent
TEMP=pathlib.Path(tempfile.mkdtemp(prefix='independent-runner-review-',dir='/tmp'))
real_memory=job.memory_sample
count=0
def fails_during_run():
    global count
    count+=1
    if count>=4:raise RuntimeError('injected accounting failure')
    return real_memory()
code='''import os,signal,time
pid=os.fork()
if pid==0:
 signal.signal(signal.SIGTERM,signal.SIG_IGN)
 open('child','w').write(str(os.getpid()))
 time.sleep(30)
else:time.sleep(30)
'''
with patch.object(job,'memory_sample',side_effect=fails_during_run):
    attempt,result=job.run([sys.executable,'-c',code],TEMP,TEMP/'attempts',[],[],10,job.GIB,2*job.GIB,lock=TEMP/'lock',interval=.03)
assert result['status']=='runner_failed'
assert 'injected accounting failure' in result['failure']
child=int((TEMP/'child').read_text());assert job.process_info(child) is None
shutil.copytree(attempt,HERE/'monitor-failure')
monitor_result={'status':result['status'],'failure':result['failure'],'child_gone':True}
# Baseline memory monitoring succeeds; inject an OOM counter change solely in
# the final sample, after the command has completed. This tests evidence gates.
calls=0
def oom_final():
    global calls
    calls+=1
    x=real_memory()
    if calls>1:
        for row in x['cgroups']:row['events']['oom_kill']=row['events'].get('oom_kill',0)+1
    return x
with patch.object(job,'memory_sample',side_effect=oom_final):
    attempt,result=job.run([sys.executable,'-c','pass'],TEMP,TEMP/'attempts',[],[],10,job.GIB,2*job.GIB,lock=TEMP/'lock',interval=.03)
assert result['status']=='runner_failed'
assert 'cgroup OOM observed' in result['failure']
shutil.copytree(attempt,HERE/'oom-counter-change')
report={'runner_sha256':job.sha(ROOT/'verification/cloud/linux_job.py'),'monitor_failure':monitor_result,'oom_counter_change':{'status':result['status'],'failure':result['failure']},'proof_acceptance':False,'full_port_complete':False}
(HERE/'results.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
