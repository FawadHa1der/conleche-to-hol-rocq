from pathlib import Path
import json,hashlib,re,time,os,signal,datetime,subprocess,sys
R=Path('/work/port');B=Path('/tmp/conleche-field-debug');L=R/'verification/logs';D=Path('/tmp/conleche-fitted-actual-node-hpredecessor-debug');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
label=sys.argv[1];assert re.fullmatch('[a-z0-9-]+',label)
boot=L/'hol-forward-hpred-warm-checkpoint.json';assert sha(boot)=='7186a265b2169eb84ced8d83473fb6a6946e671137eb464256d845f3244a01ee'
s=json.loads(boot.read_text());pid=s['parent_pid'];proc=Path('/proc')/str(pid)
def identity():
 assert int((B/'forward-hpred-server.pid').read_text())==pid
 assert int((proc/'stat').read_text().rsplit(')',1)[1].split()[19])==s['parent_start_ticks']
 assert (proc/'cmdline').read_bytes()==b'ocamlrun\x00/tmp/conleche-field-debug/kernel\x00'
 assert sha(B/'kernel')==s['kernel_sha256']
 assert sha(Path('/tmp/hol-forward-hpred-baseline-units.txt'))==s['baseline_sha256']
 for ext,h in s['server_objects'].items():assert sha(B/('forward_hpred_server'+ext))==h
def idle():
 identity();assert not(B/'forward-hpred-active.pid').exists()
 assert not(proc/'task'/str(pid)/'children').read_text().strip()
idle();entries=json.loads(Path('/tmp/hol-fitted-actual-node-hpredecessor-compiled.json').read_text());assert len(entries)==1
e=entries[0];n=e['unit'];assert n=='Source_fitted_actual_node_hpredecessor' and n not in s['baseline_units']
src=R/'hol-light'/(n.lower()+'.ml');obj=D/(n.lower()+'.cmo')
def checkfiles():
 assert sha(src)==e['source_sha256'] and sha(obj.with_suffix('.ml'))==e['source_sha256']
 for ext in ['.cmo','.cmi']:assert sha(obj.with_suffix(ext))==e['files'][ext]['sha256']
checkfiles();preflight=L/'hol-forward-hpred-warm-preflight-v2.json';assert sha(preflight)=='958512bc6ab3f59fb5e49058e04dcab06ad7d0d02f579034b0a5e8f3f8bb670e'
pre=json.loads(preflight.read_text());loaded=set(s['baseline_units']);objects=[]
assert n in pre['excluded_fresh_modules'] and n not in loaded
assert set(pre['target_order'])<=loaded
info=subprocess.check_output(['ocamlobjinfo',str(obj)],text=True)
deps=set(info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split());deps.update(re.findall(r'^open ([A-Z][A-Za-z0-9_]*)\s*;;',src.read_text(),re.M));assert deps<=loaded,deps-loaded
exports=re.findall(r'"(SOURCE_[A-Z0-9_]+)",\1',src.read_text());assert exports==['SOURCE_FITTED_ACTUAL_NODE_HPREDECESSOR']
out=L/('hol-actual-node-hpred-'+label+'.log');snapshot=L/('hol-actual-node-hpred-'+label+'.ml');attempt=L/('hol-actual-node-hpred-'+label+'-attempt.json');assert not any(p.exists()for p in [out,snapshot,attempt]);snapshot.write_bytes(src.read_bytes())
available=lambda:int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0])
floor=available();assert floor>=2097152,'Prequeue memory floor'
log=B/'forward-hpred-debug.log';offset=log.stat().st_size;seen='';start=time.monotonic();peak=0
with(B/'forward-hpred-queue').open('w')as f:f.write(' '.join(objects+[str(obj)])+'\n')
def stop_child():
 children=(proc/'task'/str(pid)/'children').read_text().split();assert len(children)<=1
 if not children:return
 c=Path('/proc')/children[0]
 try:
  assert int((c/'status').read_text().split('PPid:')[1].split()[0])==pid
  assert(c/'cmdline').read_bytes()==(proc/'cmdline').read_bytes();os.kill(int(children[0]),signal.SIGTERM)
 except(FileNotFoundError,ProcessLookupError):pass
while True:
 with log.open()as f:f.seek(offset);seen+=f.read();offset=f.tell()
 if '[FORWARD HPRED READY]'in seen:break
 a=available();floor=min(floor,a)
 if time.monotonic()-start>90 or a<2097152:
  stop_child();seen+=f'\n[ACTUAL NODE HPRED GUARD STOP] deadline_or_memory available={a}\n';break
 active=B/'forward-hpred-active.pid'
 if active.exists():
  try:
   child=int(active.read_text());st=Path(f'/proc/{child}/status').read_text();assert int(st.split('PPid:')[1].split()[0])==pid
   rss=int(st.split('VmRSS:')[1].split()[0]);peak=max(peak,rss)
   if rss>1048576:stop_child();seen+=f'\n[ACTUAL NODE HPRED GUARD STOP] rss={rss}\n';break
  except(FileNotFoundError,ProcessLookupError,IndexError):pass
 time.sleep(.1)
elapsed=round(time.monotonic()-start,2);out.write_text(f'[ACTUAL NODE HPRED TARGET] elapsed={elapsed} peakKiB={peak} minAvailableKiB={floor}\n'+seen)
for _ in range(100):
 if not(B/'forward-hpred-active.pid').exists()and not(proc/'task'/str(pid)/'children').read_text().strip():break
 time.sleep(.1)
idle();checkfiles()
passed=all(t in seen for t in ['[FORWARD HPRED PASS]','[FORWARD HPRED READY]'])and not any(t in seen for t in ['GUARD STOP',' FAIL]','Exception','Fatal error'])
audit={'status':'passed'if passed else'failed_preserved','elapsed_seconds':elapsed,'peak_kib':peak,'minimum_available_kib':floor,'bootstrap_checkpoint':str(boot.relative_to(R)),'bootstrap_checkpoint_sha256':sha(boot),'parent_pid':pid,'parent_start_ticks':s['parent_start_ticks'],'actual_child_exit_verified':True,'fresh_compilations':entries,'prerequisite_preflight':str(preflight.relative_to(R)),'prerequisite_preflight_sha256':sha(preflight),'source_snapshot':str(snapshot.relative_to(R)),'source_snapshot_sha256':sha(snapshot),'log':str(out.relative_to(R)),'kernel_log_sha256':sha(out),'resource_limits':{'timeout_seconds':90,'rss_kib':1048576,'minimum_available_kib':2097152},'helper_source':str(Path(__file__).relative_to(R)),'helper_source_sha256':sha(Path(__file__))}
attempt.write_text(json.dumps(audit,indent=2)+'\n');print('ACTUAL CHILD EXIT',passed,elapsed,peak,floor,flush=True)
if not passed:print(seen[-10000:]);sys.exit(1)
for th in exports:assert re.search(r'VERIFIED\] '+th+r'\b',seen)
cp=L/'hol-fitted-actual-node-hpredecessor-checkpoint.json';assert not cp.exists()
audit.update(recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),exit_code=0,new_module_count=1,new_theorem_count=1,module_exports={n:exports},theorems=exports,source_sha256={str(src.relative_to(R)):sha(src)},object_sha256={n+'.cmo':sha(obj)},interface_sha256={n+'.cmi':sha(obj.with_suffix('.cmi'))},runner_registration='pending',scope='An actual arbitrary admissible nonroot candidate fit and checked class tag derive executed constructor/rule, selected checked contexts and group readback agreement, then every nonroot predecessor. Finite relational kit and fifth graph law remain pending.')
cp.write_text(json.dumps(audit,indent=2)+'\n');print('SEALED',sha(cp),flush=True)
