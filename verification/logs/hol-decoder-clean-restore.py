from pathlib import Path
import json,hashlib,subprocess,time,os,signal,re,datetime,sys
r=Path('/work/port');b=Path('/tmp/conleche-field-debug');c=Path('/tmp/conleche-decoder-clean-resume');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();d=json.loads(Path('/tmp/hol-decoder-extension-preflight.json').read_text());assert not d['missing']and not d['outside'];common=r/'verification/logs/hol-common-resume-checkpoint.json';prior=json.loads(common.read_text());baseline=set(prior['baseline_units']);fresh={x['unit']:x for x in d['fresh']}
def verify():
 for p,v in d['files'].items():assert sha(Path(p))==v['sha256'],p
 for n in d['order']:
  src=(c if n in fresh else b)/(n.lower()+'.ml');assert src.read_bytes()==(r/'hol-light'/src.name).read_bytes(),n
verify();server=(b/'decoder_debug_server.ml').read_text().replace('decoder','decoder-resume').replace('DECODER','DECODER RESUME');serverpath=c/'decoder_resume_server.ml';serverpath.write_text(server)
subprocess.run(['ocamlc','-g','-I','+unix','-I','+dynlink','-c',str(serverpath)],check=True)
objpaths=[str((c if n in fresh else b)/(n.lower()+'.cmo'))for n in d['order']]+[str(serverpath.with_suffix('.cmo'))]
log=b/'resume-debug.log';offset=log.stat().st_size;start=time.monotonic();peak=0;floor=1<<50;seen=''
with(b/'resume-queue').open('w')as f:f.write(' '.join(objpaths)+'\n')
while True:
 with log.open()as f:f.seek(offset);chunk=f.read();offset=f.tell()
 seen+=chunk
 if '[RESUME DEBUG READY]'in seen:break
 pidfile=b/'resume-active.pid'
 if pidfile.exists():
  try:
   pid=int(pidfile.read_text());status=Path('/proc/'+str(pid)+'/status').read_text();rss=int(status.split('VmRSS:')[1].split()[0]);avail=int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0]);peak=max(peak,rss);floor=min(floor,avail)
   if rss>1048576 or avail<2097152 or time.monotonic()-start>1200:
    os.kill(pid,signal.SIGTERM);seen+='\n[DECODER CLEAN RESTORE RESOURCE STOP] '+str((rss,avail))+'\n';break
  except(FileNotFoundError,ProcessLookupError,IndexError):pass
 time.sleep(.2)
elapsed=round(time.monotonic()-start,2);target=r/'verification/logs/hol-decoder-clean-resume-target.log';target.write_text(seen);assert '[RESUME DEBUG PASS]'in seen and '[RESUME DEBUG FAIL]'not in seen,seen[-5000:];verify()
pid=int((b/'decoder-resume-server.pid').read_text());status=Path('/proc/'+str(pid)+'/status').read_text();units=Path('/tmp/hol-decoder-resume-baseline-units.txt').read_text().split();assert baseline<=set(units);assert set(d['order'])<=set(units)
j={'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'passed original-name clean decoder branch restoration','scope':'Replayed every decoder extension, replacing all five affected prior proof units under original names with exact-source minimal-import recompilations; stale draft interface is absent from every replacement. Final integrated all-source replay remains required.','parent_pid':pid,'parent_rss_kib':int(status.split('VmRSS:')[1].split()[0]),'elapsed_seconds':elapsed,'peak_rss_kib':peak,'minimum_available_kib':floor,'common_checkpoint':str(common.relative_to(r)),'common_checkpoint_sha256':sha(common),'baseline_units':units,'loaded_additions':d['order'],'files':d['files'],'fresh_compilations':[v for v in d['fresh']if v['unit']!='Source_selected_nested_iota'],'log':str(target.relative_to(r)),'log_sha256':sha(target),'server_source_sha256':sha(serverpath),'server_object_sha256':sha(serverpath.with_suffix('.cmo')),'historical_interface_note':'verification/logs/hol-runtime-model-draft-interface-note.json','historical_interface_note_sha256':sha(r/'verification/logs/hol-runtime-model-draft-interface-note.json'),'historical_note_status':'original unavailable interface bytes are not reconstructed or claimed verified; current branch uses newly compiled replacements'}
(r/'verification/logs/hol-decoder-clean-resume-checkpoint.json').write_text(json.dumps(j,indent=2)+'\n');(r/'verification/logs/hol-decoder-clean-resume-server.ml').write_bytes(serverpath.read_bytes());print('PASS DECODER CLEAN RESTORE',len(d['order']),'units',len(units),'pid',pid,'seconds',elapsed,'peak',peak,flush=True)
