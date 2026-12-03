"""Restore sealed Forest proof objects only after an explicitly approved restart.
This is an intermediate recovery, not the final fresh-source verification.
"""
from pathlib import Path
import argparse,datetime,hashlib,json,os,signal,subprocess,time
p=argparse.ArgumentParser();p.add_argument('--run-after-approved-restart',action='store_true');p.add_argument('--seconds',type=int,default=3600);p.add_argument('--rss-kib',type=int,default=1048576);p.add_argument('--available-kib',type=int,default=2097152);a=p.parse_args()
assert a.run_after_approved_restart,'Explicit restart/recovery authorization is required; this script does not restart Docker.'
R=Path('/work/port');L=R/'verification/logs';B=Path('/tmp/conleche-field-debug');M=L/'hol-forward-forest-cold-recovery-inventory.json';d=json.loads(M.read_text());sha=lambda q:hashlib.sha256(q.read_bytes()).hexdigest()
old=Path('/proc/42205/cmdline')
assert not old.exists() or str(B/'kernel').encode() not in old.read_bytes(),'The preserved Forest parent is still live.'
# Proof receipts and every source/object/interface identity must still match.
for path,v in d['artifacts'].items():
 q=Path(path)
 if str(q).startswith('/work/port/verification/logs/hol-') and q.suffix=='.json':assert sha(q)==v['sha256'],str(q)
assert sha(Path(d['kernel']))==d['kernel_sha256']
for n,v in d['units'].items():
 for key in ['source','object','interface']:assert sha(Path(v[key]))==v[key+'_sha256'],(n,key)
 assert sha(R/'hol-light'/(n.lower()+'.ml'))==v['source_sha256'],n
for path in [d['final_server'],str(B/'forward_forest_server.ml'),str(B/'forward_forest_server.cmi')]:assert sha(Path(path))==d['artifacts'][path]['sha256'],path
stamp=datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%SZ');C=Path('/tmp')/('conleche-forest-cold-'+stamp);C.mkdir()
source=L/'hol-forward-forest-cold-recovery-loader.ml';assert sha(source)==d['artifacts'][str(source)]['sha256']
loader=C/'forest_cold_loader.ml';loader.write_bytes(source.read_bytes());subprocess.run(['ocamlc','-g','-c',str(loader)],check=True)
inputs=C/'input.txt';inputs.write_text(str(loader.with_suffix('.cmo'))+'\nquit\n')
log=L/('hol-forward-forest-cold-recovery-'+stamp+'.log');assert not log.exists()
# Preserve the old helper state before the exact server replaces its PID/baseline.
for q in [B/'forward-forest-server.pid',Path('/tmp/hol-forward-forest-baseline-units.txt')]:
 if q.exists():(C/(q.name+'.before')).write_bytes(q.read_bytes())
start=time.monotonic();peak=0;floor=1<<50;stopped=None
with log.open('x')as out,inputs.open()as inp:
 child=subprocess.Popen(['ocamlrun',d['kernel']],stdin=inp,stdout=out,stderr=subprocess.STDOUT,start_new_session=True,env={**os.environ,'HOLLIGHT_DIR':'/usr/share/hol-light','OCAMLRUNPARAM':'o=20'})
 while child.poll()is None:
  av=int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0]);rss=0
  for f in Path('/proc').glob('[0-9]*/stat'):
   try:
    st=f.read_text().rsplit(')',1)[1].split()
    if int(st[2])==child.pid:rss+=int(st[21])*4
   except(FileNotFoundError,ProcessLookupError):pass
  peak=max(peak,rss);floor=min(floor,av)
  if rss>a.rss_kib or av<a.available_kib or time.monotonic()-start>a.seconds:
   stopped={'rss_kib':rss,'available_kib':av,'seconds':round(time.monotonic()-start,2)};os.killpg(child.pid,signal.SIGTERM);child.wait();break
  time.sleep(.5)
 raw=log.read_text();done=[line.removeprefix('[FOREST COLD DONE] ')for line in raw.splitlines()if line.startswith('[FOREST COLD DONE] ')]
 expected=[d['units'][n]['object']for n in d['load_order']]
 passed=child.returncode==0 and stopped is None and done==expected and '[FORWARD FOREST SERVER STARTED]'in raw and '[FIELD DEBUG PASS]'in raw and '[FIELD DEBUG FAIL]'not in raw
report={'status':'passed_intermediate_cold_recovery'if passed else 'cold_recovery_failed_or_guarded','inventory_sha256':sha(M),'kernel_sha256':d['kernel_sha256'],'loader_sha256':sha(loader),'loader_object_sha256':sha(loader.with_suffix('.cmo')),'elapsed_seconds':round(time.monotonic()-start,2),'peak_group_rss_kib':peak,'minimum_available_kib':floor,'limits':vars(a),'stop':stopped,'exit_code':child.returncode,'completed_count':len(done),'expected_count':len(expected),'log':str(log.relative_to(R)),'log_sha256':sha(log),'work_directory':str(C),'limitation':d['limitation'],'mandatory_final_replay':d['mandatory_final_replay']}
if passed:
 pid=int((B/'forward-forest-server.pid').read_text());assert Path('/proc') .joinpath(str(pid)).exists();actual=set(Path('/tmp/hol-forward-forest-baseline-units.txt').read_text().split());assert set(d['load_order'])<=actual
 report.update(parent_pid=pid,baseline_units=sorted(actual),baseline_sha256=sha(Path('/tmp/hol-forward-forest-baseline-units.txt')))
receipt=L/('hol-forward-forest-cold-recovery-'+stamp+'-checkpoint.json');receipt.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'seconds':report['elapsed_seconds'],'completed':len(done),'receipt':str(receipt),'sha256':sha(receipt)}));raise SystemExit(0 if passed else 1)
