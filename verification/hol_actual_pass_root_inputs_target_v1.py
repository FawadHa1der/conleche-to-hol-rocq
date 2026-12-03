from pathlib import Path
import json,hashlib,re,time,os,signal,datetime,subprocess,sys
R=Path('/work/port');B=Path('/tmp/conleche-field-debug');L=R/'verification/logs';D=Path('/tmp/conleche-fitted-actual-pass-root-inputs-debug');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
label=sys.argv[1];assert re.fullmatch('[a-z0-9-]+',label)
boot=L/'hol-forward-relkit-warm-checkpoint.json';assert sha(boot)=='f3f77dc5c7ecec133f2ac3977e87b3b6861d3699aae133df729c361f365deae2'
s=json.loads(boot.read_text());pid=s['parent_pid'];proc=Path('/proc')/str(pid)
def identity():
 assert int((B/'forward-relkit-server.pid').read_text())==pid
 assert int((proc/'stat').read_text().rsplit(')',1)[1].split()[19])==s['parent_start_ticks']
 assert (proc/'cmdline').read_bytes()==b'ocamlrun\x00/tmp/conleche-field-debug/kernel\x00'
 assert sha(B/'kernel')==s['kernel_sha256']
 assert sha(Path('/tmp/hol-forward-relkit-baseline-units.txt'))==s['baseline_sha256']
 for ext,h in s['server_objects'].items():assert sha(B/('forward_relkit_server'+ext))==h
def idle():
 identity();assert not(B/'forward-relkit-active.pid').exists()
 assert not(proc/'task'/str(pid)/'children').read_text().strip()
idle();entries=json.loads(Path('/tmp/hol-fitted-actual-pass-root-inputs-compiled.json').read_text());assert len(entries)==1
e=entries[0];n=e['unit'];assert n=='Source_fitted_actual_pass_root_inputs' and n not in s['baseline_units']
src=R/'hol-light'/(n.lower()+'.ml');obj=D/(n.lower()+'.cmo')
def checkfiles():
 assert sha(src)==e['source_sha256'] and sha(obj.with_suffix('.ml'))==e['source_sha256']
 for ext in ['.cmo','.cmi']:assert sha(obj.with_suffix(ext))==e['files'][ext]['sha256']
checkfiles();preflight=L/'hol-actual-pass-root-inputs-preflight-v1.json';assert sha(preflight)=='bb8f9a96c98160e4d882b0579bacff186fc1adae36dda96058dcac33baad8d38'
pre=json.loads(preflight.read_text());assert pre['fresh_modules']==[n];loaded=set(s['baseline_units']);objects=[]
for dep in pre['target_order']:
 if dep==n:continue
 assert dep not in loaded;f=pre['files'][dep];o=Path(f['object'])
 for ext,h in f['files'].items():assert sha(o.with_suffix(ext))==h
 assert sha(R/f['source'])==f['files']['.ml']
 ev=pre['dependency_receipts'][dep];cp=R/ev['checkpoint'];assert sha(cp)==ev['checkpoint_sha256'];c=json.loads(cp.read_text());valid=False
 for pk,hk in [('log','kernel_log_sha256'),('log','log_sha256'),('target_log','target_log_sha256')]:
  if c.get(pk)and c.get(hk):
   p=R/c[pk];p=p if p.exists()else R/'verification'/c[pk];assert sha(p)==c[hk];valid=True
 assert valid
 if ev['interface_evidence']=='current_cmi_self_digest_matches_exact_sealed_cmo':
  oi=subprocess.check_output(['ocamlobjinfo',str(o)],text=True);ci=subprocess.check_output(['ocamlobjinfo',str(o.with_suffix('.cmi'))],text=True);pat=r'^\s*([0-9a-f]{32})\s+'+re.escape(dep)+r'$'
  assert re.findall(pat,oi,re.M)==re.findall(pat,ci,re.M)==[ev['sealed_cmo_self_interface_digest']]
 else:assert ev['interface_evidence']=='exact_receipt_sha256'
 inf=subprocess.check_output(['ocamlobjinfo',str(o)],text=True);ds=set(inf.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split());ds.update(re.findall(r'^open ([A-Z][A-Za-z0-9_]*)\s*;;',(R/f['source']).read_text(),re.M));assert ds<=loaded,(dep,ds-loaded);loaded.add(dep);objects.append(str(o))
assert len(objects)==7
info=subprocess.check_output(['ocamlobjinfo',str(obj)],text=True)
deps=set(info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split());deps.update(re.findall(r'^open ([A-Z][A-Za-z0-9_]*)\s*;;',src.read_text(),re.M));assert deps<=loaded,deps-loaded
# Authenticate each queued interface, and check every queued cross-import CRC.
queued=objects+[str(obj)];self_crc={};queued_info={}
for filename in queued:
 o=Path(filename);i=subprocess.check_output(['ocamlobjinfo',str(o)],text=True)
 unit=re.search(r'^Unit name: (\w+)$',i,re.M).group(1)
 pat=r'^\s*([0-9a-f]{32})\s+'+re.escape(unit)+r'$'
 a=re.findall(pat,i,re.M);ci=subprocess.check_output(['ocamlobjinfo',str(o.with_suffix('.cmi'))],text=True)
 assert len(a)==1 and re.findall(pat,ci,re.M)==a,(unit,'object/interface CRC mismatch')
 self_crc[unit]=a[0];queued_info[unit]=i
for unit,i in queued_info.items():
 for digest,dep in re.findall(r'^\s*([0-9a-f]{32})\s+(\w+)$',i,re.M):
  if dep in self_crc:assert digest==self_crc[dep],(unit,dep,'queued cross-import mismatch')
exports=re.findall(r'"(SOURCE_[A-Z0-9_]+)",\1',src.read_text());assert exports==['SOURCE_ACTUAL_PASS_ROOT_INPUTS']
out=L/('hol-actual-pass-root-inputs-'+label+'.log');snapshot=L/('hol-actual-pass-root-inputs-'+label+'.ml');attempt=L/('hol-actual-pass-root-inputs-'+label+'-attempt.json');assert not any(p.exists()for p in [out,snapshot,attempt]);snapshot.write_bytes(src.read_bytes())
available=lambda:int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0])
floor=available();assert floor>=2097152,'Prequeue memory floor'
log=B/'forward-relkit-debug.log';offset=log.stat().st_size;seen='';start=time.monotonic();peak=0
with(B/'forward-relkit-queue').open('w')as f:f.write(' '.join(objects+[str(obj)])+'\n')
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
 if '[FORWARD RELKIT READY]'in seen:break
 a=available();floor=min(floor,a)
 if time.monotonic()-start>90 or a<2097152:
  stop_child();seen+=f'\n[ACTUAL PASS ROOT INPUTS GUARD STOP] deadline_or_memory available={a}\n';break
 active=B/'forward-relkit-active.pid'
 if active.exists():
  try:
   child=int(active.read_text());st=Path(f'/proc/{child}/status').read_text();assert int(st.split('PPid:')[1].split()[0])==pid
   rss=int(st.split('VmRSS:')[1].split()[0]);peak=max(peak,rss)
   if rss>1048576:stop_child();seen+=f'\n[ACTUAL PASS ROOT INPUTS GUARD STOP] rss={rss}\n';break
  except(FileNotFoundError,ProcessLookupError,IndexError):pass
 time.sleep(.1)
elapsed=round(time.monotonic()-start,2);out.write_text(f'[ACTUAL PASS ROOT INPUTS TARGET] elapsed={elapsed} peakKiB={peak} minAvailableKiB={floor}\n'+seen)
for _ in range(100):
 if not(B/'forward-relkit-active.pid').exists()and not(proc/'task'/str(pid)/'children').read_text().strip():break
 time.sleep(.1)
idle();checkfiles()
passed=all(t in seen for t in ['[FORWARD RELKIT PASS]','[FORWARD RELKIT READY]'])and not any(t in seen for t in ['GUARD STOP',' FAIL]','Exception','Fatal error'])
audit={'status':'passed'if passed else'failed_preserved','elapsed_seconds':elapsed,'peak_kib':peak,'minimum_available_kib':floor,'bootstrap_checkpoint':str(boot.relative_to(R)),'bootstrap_checkpoint_sha256':sha(boot),'parent_pid':pid,'parent_start_ticks':s['parent_start_ticks'],'actual_child_exit_verified':True,'fresh_compilations':entries,'prerequisite_preflight':str(preflight.relative_to(R)),'prerequisite_preflight_sha256':sha(preflight),'source_snapshot':str(snapshot.relative_to(R)),'source_snapshot_sha256':sha(snapshot),'log':str(out.relative_to(R)),'kernel_log_sha256':sha(out),'resource_limits':{'timeout_seconds':90,'rss_kib':1048576,'minimum_available_kib':2097152},'helper_source':str(Path(__file__).relative_to(R)),'helper_source_sha256':sha(Path(__file__))}
attempt.write_text(json.dumps(audit,indent=2)+'\n');print('ACTUAL CHILD EXIT',passed,elapsed,peak,floor,flush=True)
if not passed:print(seen[-10000:]);sys.exit(1)
for th in exports:assert re.search(r'VERIFIED\] '+th+r'\b',seen)
cp=L/'hol-fitted-actual-pass-root-inputs-checkpoint.json';assert not cp.exists()
audit.update(recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),exit_code=0,new_module_count=1,new_theorem_count=1,module_exports={n:exports},theorems=exports,source_sha256={str(src.relative_to(R)):sha(src)},object_sha256={n+'.cmo':sha(obj)},interface_sha256={n+'.cmi':sha(obj.with_suffix('.cmi'))},runner_registration='pending',scope='Actual accepted history and block pass, concrete native constructor state and the fitted generated prefix derive root carrier restoration and ambient root/parameter context satisfaction. No readback, fit or context-satisfaction callback is assumed. Full static-package and GraphRecKit/fold integration remain pending.')
cp.write_text(json.dumps(audit,indent=2)+'\n');print('SEALED',sha(cp),flush=True)
