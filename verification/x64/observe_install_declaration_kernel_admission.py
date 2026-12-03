from pathlib import Path
import datetime,json,re,subprocess,time
root=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port')
out=root/'verification/logs/x64-install-declaration-kernel-admission-v1.json'
assert not out.exists()
record={'started_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'waiting for original kernel memory admission','required_actually_free_kib':3355443,'launch_headroom_kib':262144,'samples':[],'checker_launched':False,'full_port_complete':False}
deadline=time.monotonic()+180
while True:
 vm=subprocess.check_output(['/usr/bin/vm_stat'],text=True)
 size=int(re.search(r'page size of (\d+) bytes',vm).group(1))
 free=int(re.search(r'^Pages free:\s*(\d+)\.',vm,re.M).group(1))*size//1024
 pressure=subprocess.check_output(['/usr/bin/memory_pressure','-Q'],text=True)
 percentage=int(re.search(r'free percentage: (\d+)%',pressure).group(1))
 record['samples'].append({'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'actually_free_kib':free,'reported_free_percentage':percentage})
 if free>=3355443+262144 and percentage>=20:
  record['status']='admission observed; launching helper, which revalidates identities and memory before checker'
  command=['python3','verification/x64/verify_checker_install_declaration_native.py','--audit']
  print('Starting unchanged-guard kernel helper',flush=True)
  result=subprocess.run(command,cwd=root)
  record['helper_exit_code']=result.returncode
  record['helper_wait_completed']=True
  receipts=list((root.parent/'.proof-native/x64-install-declaration5564').glob('native-checkpoint-attempt*.json'))
  record['checker_launched']=bool(receipts)
  record['status']='helper terminated; consult receipt for kernel outcome'
  break
 if time.monotonic()>=deadline:
  record['status']='bounded admission observation ended; no helper or checker launched'
  break
 time.sleep(5)
record['finished_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat()
out.write_text(json.dumps(record,indent=2)+'\n')
print(record['status'],flush=True)
