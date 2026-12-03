"""Replay only the exact nine sealed projection joins."""
from pathlib import Path
import datetime, hashlib, json, os, re, signal, subprocess, time

r=Path('/work/port'); b=Path('/tmp/conleche-field-debug'); l=r/'verification/logs'
d=Path('/tmp/conleche-decoder-projection-typing'); sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
p=l/'hol-decoder-projection-typing-preflight.json'
assert sha(p)=='c71927ade26b37957f9ab75f207e640239fc353a664cae7460924667f4ce7992'
j=json.loads(p.read_text()); boot=r/j['bootstrap_checkpoint']; base=json.loads(boot.read_text())
assert sha(boot)==j['bootstrap_checkpoint_sha256']=='8b35266a085533b68528b18530ac0c99afb49cbfb97562930470bb1d04ed3463'
assert len(j['entries'])==9 and sum(len(e['exports']) for e in j['entries'])==13
assert len({e['unit'] for e in j['entries']})==9
parent=base['parent_pid']; assert parent==j['parent_pid']==68392
proc=Path('/proc')/str(parent); oldbase=Path('/tmp/hol-decoder-projection-inputs-baseline-units.txt')
oldunits=set(base['baseline_units']); assert oldunits==set(oldbase.read_text().split())
assert not oldunits.intersection(e['unit'] for e in j['entries'])
kernel_hash=sha(b/'kernel'); oldbase_hash=sha(oldbase)
assert kernel_hash==base['kernel_sha256']=='079641fe41cd375920322b3982319a0b82a48f9b028397952d0d828311d8635f'
assert oldbase_hash==base['baseline_sha256']=='79420a70ec84cd19725367240df83eaa2199cf256e49b781e53876876c0a763a'
server_source=l/'hol-decoder-projection-typing-warm-server.ml'
assert sha(server_source)=='7b49f14f3f2509b50ed4cea64f5a0954e57118f68ed6ae710fedbbd300b4d1f3'
def identity():
 assert sha(boot)==j['bootstrap_checkpoint_sha256']
 assert int((b/'decoder-projection-inputs-server.pid').read_text())==parent
 assert int((proc/'stat').read_text().rsplit(')',1)[1].split()[19])==14389267
 assert (proc/'cmdline').read_bytes().replace(b'\0',b' ').decode()==base['parent_identity']['command']
 assert sha(r/base['parent_identity_receipt'])==base['parent_identity_receipt_sha256']
 assert sha(b/'kernel')==kernel_hash and sha(oldbase)==oldbase_hash
 for ext,key in [('.ml','server_source_sha256'),('.cmo','server_object_sha256'),('.cmi','server_interface_sha256')]:
  assert sha(Path('/tmp/conleche-decoder-projection-inputs')/('decoder_projection_inputs_server'+ext))==base[key]
def idle():
 identity()
 assert all(not(t/'children').read_text().strip() for t in(proc/'task').iterdir())
 assert not(b/'decoder-projection-inputs-active.pid').exists()
def verify():
 assert sha(p)=='c71927ade26b37957f9ab75f207e640239fc353a664cae7460924667f4ce7992'
 for e in j['entries']:
  for key in ['source','object','interface']:assert sha(Path(e[key]))==e[key+'_sha256'],(e['unit'],key)
  for origin in e['origins']:
   assert sha(r/origin['receipt'])==origin['receipt_sha256']
   assert sha(r/origin['kernel_log'])==origin['kernel_log_sha256']
 for v in j['verifiers']:
  assert sha(r/v['path'])==v['sha256'] and sha(r/v['checkpoint'])==v['checkpoint_sha256']
 assert sha(server_source)=='7b49f14f3f2509b50ed4cea64f5a0954e57118f68ed6ae710fedbbd300b4d1f3'
idle();verify()
available=lambda:int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0])
assert available()>=2097152,'Prelaunch memory floor'
d.mkdir(exist_ok=True);srv=d/'decoder_projection_typing_server.ml'
assert not srv.exists() and not(b/'decoder-projection-typing-server.pid').exists()
srv.write_bytes(server_source.read_bytes())
stdlib=subprocess.check_output(['ocamlc','-where'],text=True).strip()
subprocess.run(['ocamlc','-g','-I',stdlib+'/unix','-I',stdlib+'/dynlink','-c',str(srv)],check=True)
idle();verify();minimum=available();assert minimum>=2097152,'Prequeue memory floor'
log=b/'decoder-projection-inputs-debug.log';offset=log.stat().st_size;seen='';start=time.monotonic();peak=0
with(b/'decoder-projection-inputs-queue').open('w')as f:
 f.write(' '.join([e['object'] for e in j['entries']]+[str(srv.with_suffix('.cmo'))])+'\n')
def stop_identified_child():
 children=(proc/'task'/str(parent)/'children').read_text().split();assert len(children)<=1,children
 if not children:return
 child=Path('/proc')/children[0]
 try:
  status=(child/'status').read_text();assert int(status.split('PPid:')[1].split()[0])==parent
  assert (child/'cmdline').read_bytes()==(proc/'cmdline').read_bytes()
  os.kill(int(children[0]),signal.SIGTERM)
 except(FileNotFoundError,ProcessLookupError):pass
while True:
 with log.open()as f:f.seek(offset);seen+=f.read();offset=f.tell()
 if '[DECODER PROJECTION INPUTS DEBUG READY]'in seen:break
 a=available();minimum=min(minimum,a)
 if time.monotonic()-start>180 or a<2097152:
  stop_identified_child();seen+='\n[PROJECTION TYPING WARM GUARD STOP] '+json.dumps({'elapsed_seconds':round(time.monotonic()-start,2),'available_kib':a})+'\n';break
 active=b/'decoder-projection-inputs-active.pid'
 if active.exists():
  try:
   pid=int(active.read_text());status=Path('/proc/'+str(pid)+'/status').read_text()
   assert int(status.split('PPid:')[1].split()[0])==parent
   rss=int(status.split('VmRSS:')[1].split()[0]);peak=max(peak,rss)
   if rss>1048576:
    stop_identified_child();seen+='\n[PROJECTION TYPING WARM GUARD STOP] rss='+str(rss)+'\n';break
  except(FileNotFoundError,ProcessLookupError,IndexError):pass
 time.sleep(.1)
elapsed=round(time.monotonic()-start,2)
passed=all(s in seen for s in ['[DECODER PROJECTION INPUTS DEBUG PASS]','[DECODER PROJECTION INPUTS DEBUG READY]','[DECODER PROJECTION TYPING SERVER STARTED]']) and not any(s in seen for s in ['GUARD STOP','DEBUG FAIL','Exception','Fatal error'])
target=l/'hol-decoder-projection-typing-warm-target.log';assert not target.exists()
target.write_text('[PROJECTION TYPING WARM] '+json.dumps({'seconds':elapsed,'peak_kib':peak,'minimum_available_kib':minimum,'passed':passed})+'\n'+seen)
for _ in range(100):
 if not(b/'decoder-projection-inputs-active.pid').exists() and not(proc/'task'/str(parent)/'children').read_text().strip():break
 time.sleep(.1)
idle();print('ACTUAL OLD CHILD EXIT',passed,elapsed,peak,minimum,flush=True)
assert passed,'Stopped attempt preserved'
verify()
for _ in range(100):
 nlog=b/'decoder-projection-typing-debug.log'
 if (b/'decoder-projection-typing-server.pid').exists() and Path('/tmp/hol-decoder-projection-typing-baseline-units.txt').exists() and nlog.exists() and '[DECODER PROJECTION TYPING DEBUG READY]'in nlog.read_text():break
 time.sleep(.1)
pid=int((b/'decoder-projection-typing-server.pid').read_text());np=Path('/proc')/str(pid)
assert pid!=parent and np.exists() and (np/'cmdline').read_bytes()==(proc/'cmdline').read_bytes()
units=Path('/tmp/hol-decoder-projection-typing-baseline-units.txt').read_text().split()
assert set(units)==oldunits|{e['unit'] for e in j['entries']}|{'Decoder_projection_typing_server'}
assert not(b/'decoder-projection-typing-active.pid').exists() and all(not(t/'children').read_text().strip()for t in(np/'task').iterdir())
assert '[DECODER PROJECTION TYPING DEBUG READY]'in(b/'decoder-projection-typing-debug.log').read_text()
for old in [65087,63839,57422,56082,69332,76218,81422,88678,94536,7771,68392]:assert Path('/proc/'+str(old)).exists()
for e in j['entries']:
 for th in e['exports']:assert re.search(r'VERIFIED\] '+re.escape(th)+r'\b',seen),th
ident={'pid':pid,'start_ticks':int((np/'stat').read_text().rsplit(')',1)[1].split()[19]),'command':(np/'cmdline').read_bytes().replace(b'\0',b' ').decode()}
ip=l/'hol-decoder-projection-typing-identity.json';assert not ip.exists();ip.write_text(json.dumps(ident,indent=2)+'\n')
out={'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'passed exact sealed projection-typing warm extension','lineage_limit':j['lineage_limit'],'scope':'Only9 previously sealed sources/13 exports replayed: actual carrier witness/row/raw fit, injection-field law, checked telescope parts, native static companions, complete native witness and checked literal body typing. Fresh native entry, table-native/table-types, final history/graph-kit and all other drafts excluded. Reference component times imply about130s; exact combined runtime unmeasured. All180s/1GiB/2GiB guards retained. Actual table installation, full declaration fold and fresh integrated replay remain open.','parent_pid':pid,'parent_identity':ident,'parent_identity_receipt':str(ip.relative_to(r)),'parent_identity_receipt_sha256':sha(ip),'parent_rss_kib':int((np/'status').read_text().split('VmRSS:')[1].split()[0]),'elapsed_seconds':elapsed,'peak_rss_kib':peak,'minimum_available_kib':minimum,'baseline_units':units,'baseline_sha256':sha(Path('/tmp/hol-decoder-projection-typing-baseline-units.txt')),'kernel_sha256':kernel_hash,'loaded_additions':[e['unit']for e in j['entries']],'source_receipts':j['entries'],'bootstrap_checkpoint':j['bootstrap_checkpoint'],'bootstrap_checkpoint_sha256':j['bootstrap_checkpoint_sha256'],'preflight_sha256':sha(p),'log':str(target.relative_to(r)),'log_sha256':sha(target),'server_source_sha256':sha(srv),'server_object_sha256':sha(srv.with_suffix('.cmo')),'server_interface_sha256':sha(srv.with_suffix('.cmi')),'helper_sha256':sha(Path(__file__)),'resource_limits':{'timeout_seconds':180,'rss_kib':1048576,'minimum_available_kib':2097152}}
cp=l/'hol-decoder-projection-typing-warm-checkpoint.json';assert not cp.exists();cp.write_text(json.dumps(out,indent=2)+'\n')
print('SEALED PROJECTION TYPING',pid,len(units),elapsed,sha(cp),flush=True)
