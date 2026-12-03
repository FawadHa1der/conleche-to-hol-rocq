"""Exact25 previously sealed units; excludes all fresh true-decoder and graph-induction targets."""
from pathlib import Path
import datetime, hashlib, json, os, re, signal, subprocess, sys, time

R=Path('/work/port'); B=Path('/tmp/conleche-field-debug'); L=R/'verification/logs'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
manifest=L/'hol-forward-relkit-import-manifest-v1.json'
assert sha(manifest)=='114106696d3fb72e51267ff2e23ce22ef39174134042aea21709d514af597b46'
data=json.loads(manifest.read_text()); previous=R/data['bootstrap']
assert sha(previous)==data['bootstrap_sha256']=='7186a265b2169eb84ced8d83473fb6a6946e671137eb464256d845f3244a01ee'
prior=json.loads(previous.read_text()); parent=prior['parent_pid']; assert parent==80763
proc=Path('/proc')/str(parent); oldbase=Path('/tmp/hol-forward-hpred-baseline-units.txt')
def identity():
 assert int((B/'forward-hpred-server.pid').read_text())==parent
 assert (proc/'cmdline').read_bytes()==b'ocamlrun\x00/tmp/conleche-field-debug/kernel\x00'
 assert int((proc/'stat').read_text().rsplit(')',1)[1].split()[19])==12464191
 assert sha(B/'kernel')==prior['kernel_sha256'] and sha(oldbase)==prior['baseline_sha256']
 for ext,h in prior['server_objects'].items():assert sha(B/('forward_hpred_server'+ext))==h
def idle():
 identity()
 assert not (B/'forward-hpred-active.pid').exists()
 assert not (proc/'task'/str(parent)/'children').read_text().strip()
idle(); loaded=set(prior['baseline_units']); assert loaded==set(oldbase.read_text().split())
fresh=set(data['fresh_modules']);assert not fresh
excluded={'Source_fitted_actual_true_decode','Source_fitted_actual_ambient_induction','Source_fitted_actual_graph_induction'}
order=[n for n in data['target_order'] if n not in fresh]; assert len(order)==25
assert not (set(order)&loaded) and not (excluded&loaded) and not (set(order)&excluded)
done=set(loaded); exports={}; paths=[]
for n in order:
 f=data['files'][n];obj=Path(f['object']);paths.append(str(obj))
 for ext,h in f['files'].items():assert sha(obj.with_suffix(ext))==h
 src=R/f['source'];assert sha(src)==f['files']['.ml']
 ev=data['dependency_receipts'][n];cp=R/ev['checkpoint'];assert sha(cp)==ev['checkpoint_sha256']
 c=json.loads(cp.read_text());valid=False
 for pk,hk in [('log','kernel_log_sha256'),('log','log_sha256'),('target_log','target_log_sha256')]:
  if c.get(pk) and c.get(hk):
   p=R/c[pk];p=p if p.exists() else R/'verification'/c[pk]
   assert sha(p)==c[hk];valid=True;old_proof_log=p.read_text()
 assert valid
 info=subprocess.check_output(['ocamlobjinfo',str(obj)],text=True)
 if ev['interface_evidence']=='current_cmi_self_digest_matches_exact_sealed_cmo':
  ci=subprocess.check_output(['ocamlobjinfo',str(obj.with_suffix('.cmi'))],text=True)
  pat=r'^\s*([0-9a-f]{32})\s+'+re.escape(n)+r'$'
  assert re.findall(pat,info,re.M)==re.findall(pat,ci,re.M)==[ev['sealed_cmo_self_interface_digest']]
 deps=set(info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split())
 deps.update(re.findall(r'^open ([A-Z][A-Za-z0-9_]*)\s*;;',src.read_text(),re.M))
 assert deps<=done,(n,deps-done);done.add(n)
 exports[n]=re.findall(r'"((?:SOURCE_|C_)[A-Z0-9_]+)",\1',src.read_text());assert exports[n]
 for theorem in exports[n]:assert re.search(r'\[[^\n]* VERIFIED\] '+theorem+r'\n',old_proof_log),(n,theorem,'missing original proof marker')
measured=[]
for name,seconds in [('hol-actual-rel-kit-initial-five-law-composition.log',79.28)]:
 p=L/name;assert p.exists();measured.append({'path':str(p.relative_to(R)),'sha256':sha(p),'seconds':seconds})
# Every queued CMI must match its sealed CMO, and queued cross-import CRCs agree.
crcs={};infos={}
for n,filename in zip(order,paths):
 o=Path(filename);info=subprocess.check_output(['ocamlobjinfo',str(o)],text=True)
 ci=subprocess.check_output(['ocamlobjinfo',str(o.with_suffix('.cmi'))],text=True)
 pat=r'^\s*([0-9a-f]{32})\s+'+re.escape(n)+r'$'
 a=re.findall(pat,info,re.M);assert len(a)==1 and re.findall(pat,ci,re.M)==a
 crcs[n]=a[0];infos[n]=info
for n,info in infos.items():
 for digest,dep in re.findall(r'^\s*([0-9a-f]{32})\s+(\w+)$',info,re.M):
  if dep in crcs:assert digest==crcs[dep],(n,dep,'queued cross-import CRC mismatch')
server_source=L/'hol-forward-relkit-bootstrap-server.ml'
frozen=L/'hol-forward-relkit-warm-preflight-v1.json'
facts={'status':'exact_sealed_preflight_passed','previous_checkpoint':str(previous.relative_to(R)),
 'previous_checkpoint_sha256':sha(previous),'previous_parent_pid':parent,'previous_parent_start_ticks':12464191,
 'previous_server_objects':prior['server_objects'],'kernel_sha256':sha(B/'kernel'),
 'previous_baseline_sha256':sha(oldbase),'import_manifest':str(manifest.relative_to(R)),
 'import_manifest_sha256':sha(manifest),'target_order':order,'object_paths':paths,
 'module_exports':exports,'dependency_receipts':data['dependency_receipts'],
 'target_files':{n:data['files'][n] for n in order},'excluded_fresh_modules':sorted(excluded),
 'baseline_units':sorted(loaded),'measured_reference_replays':measured,
 'measurement_scope':'All25 units ran successfully in the exact79.28-second finite-kit proof. The fresh kit is now sealed. Warm replay plus bootstrap is not separately measured.',
 'server_source':str(server_source.relative_to(R)),'server_source_sha256':sha(server_source),
 'helper_source':str(Path(__file__).relative_to(R)),'helper_source_sha256':sha(Path(__file__)),
 'resource_limits':{'timeout_seconds':180,'rss_kib':1048576,'minimum_available_kib':2097152}}
if sys.argv[1:]==['preflight']:
 assert not frozen.exists();frozen.write_text(json.dumps(facts,indent=2)+'\n')
 print('PREFLIGHT',len(order),'sealed units',sum(map(len,exports.values())),'exports',sha(frozen));sys.exit(0)
assert sys.argv[1:]==['run'] and facts==json.loads(frozen.read_text())
available=lambda:int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0])
assert available()>=2097152,'Prelaunch memory floor not met'
server=B/'forward_relkit_server.ml';assert not server.exists()
assert not (B/'forward-relkit-server.pid').exists()
server.write_bytes(server_source.read_bytes());stdlib=subprocess.check_output(['ocamlc','-where'],text=True).strip()
subprocess.run(['ocamlc','-g','-I',stdlib+'/unix','-c',str(server)],check=True)
idle();minimum=available();assert minimum>=2097152,'Prequeue memory floor not met'
log=B/'forward-hpred-debug.log';offset=log.stat().st_size;start=time.monotonic();seen='';peak=0
with (B/'forward-hpred-queue').open('w') as f:f.write(' '.join(paths+[str(server.with_suffix('.cmo'))])+'\n')
def stop_identified_child():
 children=(proc/'task'/str(parent)/'children').read_text().split()
 assert len(children)<=1,children
 if not children:return
 pid=int(children[0]);child=Path('/proc')/str(pid)
 try:
  stat=(child/'status').read_text()
  assert int(stat.split('PPid:')[1].split()[0])==parent
  assert (child/'cmdline').read_bytes()==(proc/'cmdline').read_bytes()
  os.kill(pid,signal.SIGTERM)
 except(FileNotFoundError,ProcessLookupError):pass
while True:
 with log.open() as f:f.seek(offset);seen+=f.read();offset=f.tell()
 if '[FORWARD HPRED READY]' in seen:break
 a=available();minimum=min(minimum,a)
 if time.monotonic()-start>180 or a<2097152:
  stop_identified_child();seen+=f'\n[RELKIT WARM GUARD STOP] deadline_or_memory available={a}\n';break
 active=B/'forward-hpred-active.pid'
 if active.exists():
  try:
   pid=int(active.read_text());stat=Path(f'/proc/{pid}/status').read_text()
   assert int(stat.split('PPid:')[1].split()[0])==parent
   rss=int(stat.split('VmRSS:')[1].split()[0]);peak=max(peak,rss);a=available();minimum=min(minimum,a)
   if rss>1048576 or a<2097152:
    os.kill(pid,signal.SIGTERM);seen+=f'\n[RELKIT WARM GUARD STOP] rss={rss} available={a}\n';break
  except(FileNotFoundError,ProcessLookupError,IndexError):pass
 time.sleep(.15)
elapsed=round(time.monotonic()-start,2)
passed=all(marker in seen for marker in ['[FORWARD HPRED PASS]','[FORWARD HPRED READY]','[FORWARD RELKIT SERVER STARTED]']) and not any(marker in seen for marker in ['GUARD STOP',' FAIL]','Exception','Exception:','Fatal error'])
out=L/'hol-forward-relkit-warm-target.log';assert not out.exists()
out.write_text(f'[RELKIT WARM] elapsed={elapsed} peakKiB={peak} minAvailableKiB={minimum} pass={passed}\n'+seen)
for _ in range(100):
 if not(B/'forward-hpred-active.pid').exists() and not(proc/'task'/str(parent)/'children').read_text().strip():break
 time.sleep(.1)
idle();print('ACTUAL OLD CHILD EXIT',passed,elapsed,peak,minimum,flush=True);assert passed,'Stopped attempt preserved'
for _ in range(100):
 newlog=B/'forward-relkit-debug.log'
 if (B/'forward-relkit-server.pid').exists() and Path('/tmp/hol-forward-relkit-baseline-units.txt').exists() and newlog.exists() and '[FORWARD RELKIT READY]'in newlog.read_text():break
 time.sleep(.1)
newpid=int((B/'forward-relkit-server.pid').read_text());np=Path('/proc')/str(newpid)
assert newpid!=parent and np.exists() and (np/'cmdline').read_bytes()==(proc/'cmdline').read_bytes()
newbase=Path('/tmp/hol-forward-relkit-baseline-units.txt');newloaded=set(newbase.read_text().split())
assert newloaded==done|{'Forward_relkit_server'} and not excluded&newloaded
assert not(B/'forward-relkit-active.pid').exists() and not(np/'task'/str(newpid)/'children').read_text().strip()
assert '[FORWARD RELKIT READY]'in(B/'forward-relkit-debug.log').read_text()
assert all((Path('/proc')/str(p)).exists() for p in [53134,42205,65688,75021,80763])
for n,names in exports.items():
 for name in names:assert re.search(r'\[[^\n]* VERIFIED\] '+name+r'\n',seen),(n,name)
facts.update(status='passed',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),parent_pid=newpid,
 parent_start_ticks=int((np/'stat').read_text().rsplit(')',1)[1].split()[19]),seconds=elapsed,peak_rss_kib=peak,
 minimum_available_kib=minimum,baseline_units=sorted(newloaded),baseline_sha256=sha(newbase),
 extension_count=25,theorem_count=sum(map(len,exports.values())),frozen_preflight_sha256=sha(frozen),
 server_objects={ext:sha(server.with_suffix(ext))for ext in ['.ml','.cmo','.cmi']},
 target_log=str(out.relative_to(R)),target_log_sha256=sha(out),
 scope='Only exact previously sealed dependencies replayed; no fresh target or new theorem claim. Fresh original-source integrated replay remains required.')
cp=L/'hol-forward-relkit-warm-checkpoint.json';assert not cp.exists();cp.write_text(json.dumps(facts,indent=2)+'\n')
print('SEALED',newpid,len(newloaded),sha(cp),flush=True)
