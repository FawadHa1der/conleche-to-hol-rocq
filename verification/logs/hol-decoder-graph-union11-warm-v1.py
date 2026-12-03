"""Replay only the exact 34 sealed dependency units; no fresh theorem."""
from pathlib import Path
import datetime, hashlib, json, os, re, signal, subprocess, time

r=Path('/work/port'); b=Path('/tmp/conleche-field-debug'); l=r/'verification/logs'
d=Path('/tmp/conleche-decoder-graph-union11'); sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
p=l/'hol-decoder-graph-union11-preflight.json'
assert sha(p)=='7cf058e0f85877c84161de5633c50f57dced560f2460bdb58c0b7201a14f4a01'
j=json.loads(p.read_text()); boot=r/j['bootstrap_checkpoint']; base=json.loads(boot.read_text())
assert sha(boot)==j['bootstrap_checkpoint_sha256']=='526a67298ece0b1229c3d41cfb348f0ae9f125b3ec269b9b38b1c61b6bbae652'
assert len(j['entries'])==34 and sum(len(e['exports']) for e in j['entries'])==53
assert len({e['unit'] for e in j['entries']})==34
assert [e['unit']for e in j['entries']]==['Source_positivity_installed_named_tag', 'Source_positivity_supported_node_support', 'Source_positivity_supported_frame_transport', 'Source_positivity_supported_tag_transport', 'Source_positivity_root_matched_class_ctor', 'Source_positivity_instantiated_tele', 'Source_positivity_instantiated_ctors', 'Source_positivity_instantiated_cache_gate', 'Source_positivity_instantiated_frame_run', 'Source_positivity_instantiated_fresh', 'Source_positivity_instantiated_key_run', 'Source_positivity_instantiated_container_run', 'Source_positivity_instantiated_hole', 'Source_positivity_instantiated_leaf', 'Source_positivity_instantiated_fuel', 'Source_positivity_instantiated_root', 'Source_positivity_instantiated_root_records', 'Source_positivity_instantiated_root_certificate', 'Source_positivity_root_bindings', 'Source_positivity_bound_root_certificate', 'Source_positivity_instantiated_seed_key', 'Source_positivity_instantiated_seeds', 'Source_positivity_seed_counts', 'Source_positivity_instantiated_pass', 'Source_seed_argument_bindings', 'Source_class_seed_bindings', 'Source_positivity_pass_binding_inputs', 'Source_positivity_bound_accepted_certificate', 'Source_positivity_seed_container_keys', 'Source_positivity_seed_outside_keys', 'Source_positivity_prepared_forest', 'Source_positivity_constructor_forest_support', 'Source_positivity_seed_forest_support', 'Source_positivity_supported_pass_forest']
assert 'Source_fitted_actual_pass_graph_induction'not in [e['unit']for e in j['entries']]
parent=base['parent_pid']; assert parent==j['parent_pid']==63700
proc=Path('/proc')/str(parent); oldbase=Path('/tmp/hol-decoder-graph-union10-baseline-units.txt')
oldunits=set(base['baseline_units']); assert oldunits==set(oldbase.read_text().split())
assert not oldunits.intersection(e['unit'] for e in j['entries'])
kernel_hash=sha(b/'kernel'); oldbase_hash=sha(oldbase)
assert kernel_hash==base['kernel_sha256']=='079641fe41cd375920322b3982319a0b82a48f9b028397952d0d828311d8635f'
assert oldbase_hash==base['baseline_sha256']=='febccbf6ec6d8af2ec3fe4ac0f0300e601ec911785e776b7a496107b47425620'
server_source=l/'hol-decoder-graph-union11-warm-server.ml'
assert sha(server_source)=='a3837ac59755996053f490e03f4ad71da03c8e743cf60a0d5be090dd8d69deec'
def identity():
 assert sha(boot)==j['bootstrap_checkpoint_sha256']
 assert int((b/'decoder-graph-union10-server.pid').read_text())==parent
 assert int((proc/'stat').read_text().rsplit(')',1)[1].split()[19])==14358396
 assert (proc/'cmdline').read_bytes().replace(b'\0',b' ').decode()==base['parent_identity']['command']
 assert sha(r/base['parent_identity_receipt'])==base['parent_identity_receipt_sha256']
 assert sha(b/'kernel')==kernel_hash and sha(oldbase)==oldbase_hash
 for ext,key in [('.ml','server_source_sha256'),('.cmo','server_object_sha256'),('.cmi','server_interface_sha256')]:
  assert sha(Path('/tmp/conleche-decoder-graph-union10')/('decoder_graph_union10_server'+ext))==base[key]
def idle():
 identity()
 assert all(not(t/'children').read_text().strip() for t in(proc/'task').iterdir())
 assert not(b/'decoder-graph-union10-active.pid').exists()
 assert (b/'decoder-graph-union10-debug.log').read_text().rstrip().endswith('[DECODER GRAPH UNION10 DEBUG READY]')
def verify():
 assert sha(p)=='7cf058e0f85877c84161de5633c50f57dced560f2460bdb58c0b7201a14f4a01'
 for e in j['entries']:
  for key in ['source','object','interface']:assert sha(Path(e[key]))==e[key+'_sha256'],(e['unit'],key)
  for origin in e['origins']:
   assert sha(r/origin['receipt'])==origin['receipt_sha256']
   assert sha(r/origin['kernel_log'])==origin['kernel_log_sha256']
 for v in j['verifiers']:
  assert sha(r/v['path'])==v['sha256']
  if 'checkpoint'in v:assert sha(r/v['checkpoint'])==v['checkpoint_sha256']
 assert sha(server_source)=='a3837ac59755996053f490e03f4ad71da03c8e743cf60a0d5be090dd8d69deec'
idle();verify()
available=lambda:int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0])
assert available()>=2097152,'Prelaunch memory floor'
d.mkdir(exist_ok=True);srv=d/'decoder_graph_union11_server.ml'
assert not srv.exists() and not(b/'decoder-graph-union11-server.pid').exists()
srv.write_bytes(server_source.read_bytes())
stdlib=subprocess.check_output(['ocamlc','-where'],text=True).strip()
subprocess.run(['ocamlc','-g','-I',stdlib+'/unix','-I',stdlib+'/dynlink','-c',str(srv)],check=True)
idle();verify();minimum=available();assert minimum>=2097152,'Prequeue memory floor'
log=b/'decoder-graph-union10-debug.log';offset=log.stat().st_size;seen='';start=time.monotonic();peak=0
with(b/'decoder-graph-union10-queue').open('w')as f:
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
 if '[DECODER GRAPH UNION10 DEBUG READY]'in seen:break
 a=available();minimum=min(minimum,a)
 if time.monotonic()-start>180 or a<2097152:
  stop_identified_child();seen+='\n[GRAPH UNION11 WARM GUARD STOP] '+json.dumps({'elapsed_seconds':round(time.monotonic()-start,2),'available_kib':a})+'\n';break
 active=b/'decoder-graph-union10-active.pid'
 if active.exists():
  try:
   pid=int(active.read_text());status=Path('/proc/'+str(pid)+'/status').read_text()
   assert int(status.split('PPid:')[1].split()[0])==parent
   rss=int(status.split('VmRSS:')[1].split()[0]);peak=max(peak,rss)
   if rss>1048576:
    stop_identified_child();seen+='\n[GRAPH UNION11 WARM GUARD STOP] rss='+str(rss)+'\n';break
  except(FileNotFoundError,ProcessLookupError,IndexError):pass
 time.sleep(.1)
elapsed=round(time.monotonic()-start,2)
passed=all(s in seen for s in ['[DECODER GRAPH UNION10 DEBUG PASS]','[DECODER GRAPH UNION10 DEBUG READY]','[DECODER GRAPH UNION11 SERVER STARTED]']) and not any(s in seen for s in ['GUARD STOP','DEBUG FAIL','Exception','Fatal error'])
target=l/'hol-decoder-graph-union11-warm-target.log';assert not target.exists()
target.write_text('[GRAPH UNION11 WARM] '+json.dumps({'seconds':elapsed,'peak_kib':peak,'minimum_available_kib':minimum,'passed':passed})+'\n'+seen)
for _ in range(100):
 if not(b/'decoder-graph-union10-active.pid').exists() and not(proc/'task'/str(parent)/'children').read_text().strip():break
 time.sleep(.1)
idle();print('ACTUAL OLD CHILD EXIT',passed,elapsed,peak,minimum,flush=True)
assert passed,'Stopped attempt preserved'
verify()
for _ in range(100):
 nlog=b/'decoder-graph-union11-debug.log'
 if (b/'decoder-graph-union11-server.pid').exists() and Path('/tmp/hol-decoder-graph-union11-baseline-units.txt').exists() and nlog.exists() and '[DECODER GRAPH UNION11 DEBUG READY]'in nlog.read_text():break
 time.sleep(.1)
pid=int((b/'decoder-graph-union11-server.pid').read_text());np=Path('/proc')/str(pid)
assert pid!=parent and np.exists() and (np/'cmdline').read_bytes()==(proc/'cmdline').read_bytes()
units=Path('/tmp/hol-decoder-graph-union11-baseline-units.txt').read_text().split()
assert set(units)==oldunits|{e['unit'] for e in j['entries']}|{'Decoder_graph_union11_server'}
assert not(b/'decoder-graph-union11-active.pid').exists() and all(not(t/'children').read_text().strip()for t in(np/'task').iterdir())
assert (b/'decoder-graph-union11-debug.log').read_text().rstrip().endswith('[DECODER GRAPH UNION11 DEBUG READY]')
for old in [65087,63839,57422,56082,69332,76218,81422,88678,94536,84844,80763,75021,65688,53134,42205,7771,10037,13645,18454,24831,28657,33205,40137,44838,49640,54553,59011,63700,parent]:assert Path('/proc/'+str(old)).exists()
for e in j['entries']:
 for th in e['exports']:assert re.search(r'VERIFIED\] '+re.escape(th)+r'\b',seen),th
ident={'pid':pid,'start_ticks':int((np/'stat').read_text().rsplit(')',1)[1].split()[19]),'command':(np/'cmdline').read_bytes().replace(b'\0',b' ').decode()}
ip=l/'hol-decoder-graph-union11-identity.json';assert not ip.exists();ip.write_text(json.dumps(ident,indent=2)+'\n')
out={'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'passed exact sealed graph union stage 11 warm extension','lineage_limit':j['lineage_limit'],'scope':'Stage 11 replays only 34 previously sealed dependency sources with 53 exports. This exact subset is measured separately. Historical timing references are in the exact preflight; unchanged180s guard applies with no inferred runtime bound. Fresh accepted-pass fifth-law endpoint, later staged union, complete GraphRecKit and final inductive/declaration fold remain open. No fresh theorem is loaded and all guards/parents are retained.','parent_pid':pid,'parent_identity':ident,'parent_identity_receipt':str(ip.relative_to(r)),'parent_identity_receipt_sha256':sha(ip),'parent_rss_kib':int((np/'status').read_text().split('VmRSS:')[1].split()[0]),'elapsed_seconds':elapsed,'peak_rss_kib':peak,'minimum_available_kib':minimum,'baseline_units':units,'baseline_sha256':sha(Path('/tmp/hol-decoder-graph-union11-baseline-units.txt')),'kernel_sha256':kernel_hash,'loaded_additions':[e['unit']for e in j['entries']],'source_receipts':j['entries'],'bootstrap_checkpoint':j['bootstrap_checkpoint'],'bootstrap_checkpoint_sha256':j['bootstrap_checkpoint_sha256'],'preflight_sha256':sha(p),'log':str(target.relative_to(r)),'log_sha256':sha(target),'server_source_sha256':sha(srv),'server_object_sha256':sha(srv.with_suffix('.cmo')),'server_interface_sha256':sha(srv.with_suffix('.cmi')),'helper_sha256':sha(Path(__file__)),'resource_limits':{'timeout_seconds':180,'rss_kib':1048576,'minimum_available_kib':2097152}}
cp=l/'hol-decoder-graph-union11-warm-checkpoint.json';assert not cp.exists();cp.write_text(json.dumps(out,indent=2)+'\n')
print('SEALED GRAPH UNION11',pid,len(units),elapsed,sha(cp),flush=True)
