"""Replay only the exact twenty sealed projection prerequisites."""
from pathlib import Path
import datetime, hashlib, json, os, re, signal, subprocess, time

r=Path('/work/port'); b=Path('/tmp/conleche-field-debug'); l=r/'verification/logs'
d=Path('/tmp/conleche-decoder-projection-inputs'); sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
p=l/'hol-decoder-projection-inputs-preflight.json'
assert sha(p)=='d3575bb5e6bcf09f1d2b9f5145aa0e243c1c0a4f0b598745636be39fd56bc08e'
j=json.loads(p.read_text()); boot=r/j['bootstrap_checkpoint']; base=json.loads(boot.read_text())
assert sha(boot)==j['bootstrap_checkpoint_sha256']=='f6954cebcfd73129a99c36d2f533491772bece60f9b449f478a639cd37616889'
assert len(j['entries'])==20 and sum(len(e['exports']) for e in j['entries'])==61
assert len({e['unit'] for e in j['entries']})==20
parent=base['parent_pid']; assert parent==j['parent_pid']==7771
proc=Path('/proc')/str(parent); oldbase=Path('/tmp/hol-decoder-graph-choice-baseline-units.txt')
oldunits=set(base['baseline_units']); assert oldunits==set(oldbase.read_text().split())
assert not oldunits.intersection(e['unit'] for e in j['entries'])
kernel_hash=sha(b/'kernel'); oldbase_hash=sha(oldbase)
assert kernel_hash==base['kernel_sha256']=='079641fe41cd375920322b3982319a0b82a48f9b028397952d0d828311d8635f'
assert oldbase_hash==base['baseline_sha256']=='1534c3a4a51778062587c907086ee9b2c0e2b0e4662275d980a144435b4b6e34'
server_source=l/'hol-decoder-projection-inputs-warm-server.ml'
assert sha(server_source)=='9f2d349d819b8ca1e22a82a975d82165d8bb14280f3535dcbbf58c98103b067d'
def identity():
 assert sha(boot)==j['bootstrap_checkpoint_sha256']
 assert int((b/'decoder-graph-choice-server.pid').read_text())==parent
 assert int((proc/'stat').read_text().rsplit(')',1)[1].split()[19])==13663469
 assert (proc/'cmdline').read_bytes().replace(b'\0',b' ').decode()==base['parent_identity']['command']
 assert sha(r/base['parent_identity_receipt'])==base['parent_identity_receipt_sha256']
 assert sha(b/'kernel')==kernel_hash and sha(oldbase)==oldbase_hash
 for ext,key in [('.ml','server_source_sha256'),('.cmo','server_object_sha256'),('.cmi','server_interface_sha256')]:
  assert sha(Path('/tmp/conleche-decoder-graph-choice')/('decoder_graph_choice_server'+ext))==base[key]
def idle():
 identity()
 assert all(not(t/'children').read_text().strip() for t in(proc/'task').iterdir())
 assert not(b/'decoder-graph-choice-active.pid').exists()
def verify():
 assert sha(p)=='d3575bb5e6bcf09f1d2b9f5145aa0e243c1c0a4f0b598745636be39fd56bc08e'
 for e in j['entries']:
  for key in ['source','object','interface']:assert sha(Path(e[key]))==e[key+'_sha256'],(e['unit'],key)
  for origin in e['origins']:
   assert sha(r/origin['receipt'])==origin['receipt_sha256']
   assert sha(r/origin['kernel_log'])==origin['kernel_log_sha256']
 for v in j['verifiers']:
  assert sha(r/v['path'])==v['sha256'] and sha(r/v['checkpoint'])==v['checkpoint_sha256']
 assert sha(server_source)=='9f2d349d819b8ca1e22a82a975d82165d8bb14280f3535dcbbf58c98103b067d'
idle();verify()
available=lambda:int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0])
assert available()>=2097152,'Prelaunch memory floor'
d.mkdir(exist_ok=True);srv=d/'decoder_projection_inputs_server.ml'
assert not srv.exists() and not(b/'decoder-projection-inputs-server.pid').exists()
srv.write_bytes(server_source.read_bytes())
stdlib=subprocess.check_output(['ocamlc','-where'],text=True).strip()
subprocess.run(['ocamlc','-g','-I',stdlib+'/unix','-I',stdlib+'/dynlink','-c',str(srv)],check=True)
idle();verify();minimum=available();assert minimum>=2097152,'Prequeue memory floor'
log=b/'decoder-graph-choice-debug.log';offset=log.stat().st_size;seen='';start=time.monotonic();peak=0
with(b/'decoder-graph-choice-queue').open('w')as f:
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
 if '[DECODER GRAPH CHOICE DEBUG READY]'in seen:break
 a=available();minimum=min(minimum,a)
 if time.monotonic()-start>180 or a<2097152:
  stop_identified_child();seen+='\n[PROJECTION INPUTS WARM GUARD STOP] '+json.dumps({'elapsed_seconds':round(time.monotonic()-start,2),'available_kib':a})+'\n';break
 active=b/'decoder-graph-choice-active.pid'
 if active.exists():
  try:
   pid=int(active.read_text());status=Path('/proc/'+str(pid)+'/status').read_text()
   assert int(status.split('PPid:')[1].split()[0])==parent
   rss=int(status.split('VmRSS:')[1].split()[0]);peak=max(peak,rss)
   if rss>1048576:
    stop_identified_child();seen+='\n[PROJECTION INPUTS WARM GUARD STOP] rss='+str(rss)+'\n';break
  except(FileNotFoundError,ProcessLookupError,IndexError):pass
 time.sleep(.1)
elapsed=round(time.monotonic()-start,2)
passed=all(s in seen for s in ['[DECODER GRAPH CHOICE DEBUG PASS]','[DECODER GRAPH CHOICE DEBUG READY]','[DECODER PROJECTION INPUTS SERVER STARTED]']) and not any(s in seen for s in ['GUARD STOP','DEBUG FAIL','Exception','Fatal error'])
target=l/'hol-decoder-projection-inputs-warm-target.log';assert not target.exists()
target.write_text('[PROJECTION INPUTS WARM] '+json.dumps({'seconds':elapsed,'peak_kib':peak,'minimum_available_kib':minimum,'passed':passed})+'\n'+seen)
for _ in range(100):
 if not(b/'decoder-graph-choice-active.pid').exists() and not(proc/'task'/str(parent)/'children').read_text().strip():break
 time.sleep(.1)
idle();print('ACTUAL OLD CHILD EXIT',passed,elapsed,peak,minimum,flush=True)
assert passed,'Stopped attempt preserved'
verify()
for _ in range(100):
 nlog=b/'decoder-projection-inputs-debug.log'
 if (b/'decoder-projection-inputs-server.pid').exists() and Path('/tmp/hol-decoder-projection-inputs-baseline-units.txt').exists() and nlog.exists() and '[DECODER PROJECTION INPUTS DEBUG READY]'in nlog.read_text():break
 time.sleep(.1)
pid=int((b/'decoder-projection-inputs-server.pid').read_text());np=Path('/proc')/str(pid)
assert pid!=parent and np.exists() and (np/'cmdline').read_bytes()==(proc/'cmdline').read_bytes()
units=Path('/tmp/hol-decoder-projection-inputs-baseline-units.txt').read_text().split()
assert set(units)==oldunits|{e['unit'] for e in j['entries']}|{'Decoder_projection_inputs_server'}
assert not(b/'decoder-projection-inputs-active.pid').exists() and all(not(t/'children').read_text().strip()for t in(np/'task').iterdir())
assert '[DECODER PROJECTION INPUTS DEBUG READY]'in(b/'decoder-projection-inputs-debug.log').read_text()
for old in [65087,63839,57422,56082,69332,76218,81422,88678,94536,7771]:assert Path('/proc/'+str(old)).exists()
for e in j['entries']:
 for th in e['exports']:assert re.search(r'VERIFIED\] '+re.escape(th)+r'\b',seen),th
ident={'pid':pid,'start_ticks':int((np/'stat').read_text().rsplit(')',1)[1].split()[19]),'command':(np/'cmdline').read_bytes().replace(b'\0',b' ').decode()}
ip=l/'hol-decoder-projection-inputs-identity.json';assert not ip.exists();ip.write_text(json.dumps(ident,indent=2)+'\n')
out={'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'passed exact sealed projection-inputs warm extension','lineage_limit':j['lineage_limit'],'scope':'Only20 previously sealed sources/61 exports replayed. Includes exact legacy partial-reading and partial-spine transitive objects with closed export markers. Fresh injection-fields, checked-body, native final/graph-kit and all other drafts excluded. Reference component cohorts total about96s plus the added partial-spine unit; exact combined runtime unmeasured. All180s/1GiB/2GiB guards retained. Actual installed projection typing, full declaration fold and fresh integrated replay remain open.','parent_pid':pid,'parent_identity':ident,'parent_identity_receipt':str(ip.relative_to(r)),'parent_identity_receipt_sha256':sha(ip),'parent_rss_kib':int((np/'status').read_text().split('VmRSS:')[1].split()[0]),'elapsed_seconds':elapsed,'peak_rss_kib':peak,'minimum_available_kib':minimum,'baseline_units':units,'baseline_sha256':sha(Path('/tmp/hol-decoder-projection-inputs-baseline-units.txt')),'kernel_sha256':kernel_hash,'loaded_additions':[e['unit']for e in j['entries']],'source_receipts':j['entries'],'bootstrap_checkpoint':j['bootstrap_checkpoint'],'bootstrap_checkpoint_sha256':j['bootstrap_checkpoint_sha256'],'preflight_sha256':sha(p),'log':str(target.relative_to(r)),'log_sha256':sha(target),'server_source_sha256':sha(srv),'server_object_sha256':sha(srv.with_suffix('.cmo')),'server_interface_sha256':sha(srv.with_suffix('.cmi')),'helper_sha256':sha(Path(__file__)),'resource_limits':{'timeout_seconds':180,'rss_kib':1048576,'minimum_available_kib':2097152}}
cp=l/'hol-decoder-projection-inputs-warm-checkpoint.json';assert not cp.exists();cp.write_text(json.dumps(out,indent=2)+'\n')
print('SEALED PROJECTION INPUTS',pid,len(units),elapsed,sha(cp),flush=True)
