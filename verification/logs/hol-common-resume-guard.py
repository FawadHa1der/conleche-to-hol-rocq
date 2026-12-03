from pathlib import Path
import os,signal,subprocess,time,json,hashlib,re,sys,datetime
b=Path('/tmp/conleche-field-debug');c=Path('/tmp/conleche-resume-common-clean');r=Path('/work/port');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();manifest=Path('/tmp/hol-resume-common-frozen.json');d=json.loads(manifest.read_text())
def check():
 assert sha(b/'kernel')==d['kernel_sha256']
 for n,v in d['restoration_files'].items():
  assert sha(Path(v['source']))==v['source_sha256'],n
  assert sha(Path(v['object']))==v['object_sha256'],n
  assert Path(v['source']).read_bytes()==(r/'hol-light'/(n.lower()+'.ml')).read_bytes(),n
 assert sha(c/'resume_load_common.cmo')==d['loader_object_sha256']
 assert sha(c/'resume_debug_server.cmo')==d['server_object_sha256']
check();log=r/'verification/logs/hol-common-resume-cold-target.log';start=time.monotonic();peak=0;floor=1<<50
with log.open('w')as out:
 p=subprocess.Popen(['ocamlrun',str(b/'kernel')],stdin=open('/tmp/hol-resume-common-input.txt'),stdout=out,stderr=subprocess.STDOUT,start_new_session=True,env={**os.environ,'HOLLIGHT_DIR':'/usr/share/hol-light','OCAMLRUNPARAM':'o=20'})
 Path('/tmp/hol-resume-common-active.pid').write_text(str(p.pid))
 while p.poll() is None:
  av=int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0]);rss=0
  for f in Path('/proc').glob('[0-9]*/stat'):
   try:
    st=f.read_text().rsplit(')',1)[1].split()
    if int(st[2])==p.pid:rss+=int(st[21])*4
   except(FileNotFoundError,ProcessLookupError):pass
  peak=max(peak,rss);floor=min(floor,av)
  if rss>1048576 or av<2097152 or time.monotonic()-start>1800:
   os.killpg(p.pid,signal.SIGTERM);p.wait();out.write('\n[COMMON RESTORE RESOURCE STOP] rss='+str(rss)+' available='+str(av)+'\n');out.flush();print('STOP',p.returncode,rss,av);sys.exit(137)
  time.sleep(.5)
 rc=p.returncode
elapsed=round(time.monotonic()-start,2);check();raw=log.read_text();done=re.findall(r'^\[COMMON RESTORE DONE\] (.*)$',raw,re.M)
assert rc==0 and '[FIELD DEBUG PASS]'in raw and '[FIELD DEBUG FAIL]'not in raw,(rc,raw[-3000:])
assert len(done)==528,(len(done),raw[-3000:]);assert done==[v['object']for v in d['restoration_files'].values()]
pid=int((b/'resume-server.pid').read_text());status=Path('/proc/'+str(pid)+'/status').read_text();rss=int(status.split('VmRSS:')[1].split()[0]);units=Path('/tmp/hol-resume-baseline-units.txt').read_text().split();assert set(d['common_units'])<=set(units)
report={'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'passed intermediate common HOL cold restoration','kernel_sha256':d['kernel_sha256'],'baseline_units':units,'parent_pid':pid,'parent_rss_kib':rss,'elapsed_seconds':elapsed,'peak_group_rss_kib':peak,'minimum_available_kib':floor,'log':str(log.relative_to(r)),'log_sha256':sha(log),'frozen_preflight_sha256':sha(manifest),'source_object_inputs':d['restoration_files'],'rebuilt':d['rebuilt'],'server_source_sha256':d['server_source_sha256'],'server_object_sha256':d['server_object_sha256'],'loader_source_sha256':d['loader_source_sha256'],'loader_object_sha256':d['loader_object_sha256'],'limitation':d['limitation']}
(r/'verification/logs/hol-common-resume-checkpoint.json').write_text(json.dumps(report,indent=2)+'\n');(r/'verification/logs/hol-common-resume-server.ml').write_bytes((c/'resume_debug_server.ml').read_bytes());(r/'verification/logs/hol-common-resume-loader.ml').write_bytes((c/'resume_load_common.ml').read_bytes());print('PASS shared parent',pid,'units',len(units),'seconds',elapsed,'peak',peak,flush=True)
