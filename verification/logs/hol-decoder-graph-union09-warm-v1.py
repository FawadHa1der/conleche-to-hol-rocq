"""Replay only the exact 29 sealed dependency units; no fresh theorem."""
from pathlib import Path
import datetime, hashlib, json, os, re, signal, subprocess, time

r=Path('/work/port'); b=Path('/tmp/conleche-field-debug'); l=r/'verification/logs'
d=Path('/tmp/conleche-decoder-graph-union09'); sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
p=l/'hol-decoder-graph-union09-preflight.json'
assert sha(p)=='7dc928ff9937ac32d154c321929bdf99f7e0e76a39660b66830c53f8ac0e13f8'
j=json.loads(p.read_text()); boot=r/j['bootstrap_checkpoint']; base=json.loads(boot.read_text())
assert sha(boot)==j['bootstrap_checkpoint_sha256']=='4724857611359b6ae7f4fab00b77dd5a9e7e87344d7ea83a7943488827b1d460'
assert len(j['entries'])==29 and sum(len(e['exports']) for e in j['entries'])==42
assert len({e['unit'] for e in j['entries']})==29
assert [e['unit']for e in j['entries']]==['Source_positivity_ctor_execution', 'Source_positivity_node_ctor_execution', 'Source_field_open_frame', 'Source_selected_field_images', 'Source_positivity_selected_field_frame', 'Source_normalized_field_member', 'Source_positivity_selected_leaf', 'Source_positivity_typed_field_origin', 'Source_positivity_selected_typed_path', 'Source_positivity_selected_generated_leaf', 'Source_positivity_executed_field_leaf', 'Source_k53_erasure_execution', 'Source_k53_rename_execution', 'Source_generated_k53_execution', 'Source_class_generated_k53_execution', 'Source_positivity_fitted_telescope_frames', 'Source_positivity_generated_normalized_execution', 'Source_positivity_classified_typed_leaf', 'Source_positivity_checked_frame_crest', 'Source_positivity_candidate_crest', 'Source_positivity_node_fitted_telescope', 'Source_positivity_expansion_frame_selection', 'Source_positivity_expansion_selected_datum', 'Source_positivity_expansion_forest_contexts', 'Source_positivity_expansion_prior_contexts', 'Source_positivity_expansion_true_contexts', 'Source_positivity_expansion_selected_true_contexts', 'Source_positivity_expansion_indexed_context', 'Source_positivity_expansion_named_metadata']
assert 'Source_fitted_actual_pass_graph_induction'not in [e['unit']for e in j['entries']]
parent=base['parent_pid']; assert parent==j['parent_pid']==54553
proc=Path('/proc')/str(parent); oldbase=Path('/tmp/hol-decoder-graph-union08-baseline-units.txt')
oldunits=set(base['baseline_units']); assert oldunits==set(oldbase.read_text().split())
assert not oldunits.intersection(e['unit'] for e in j['entries'])
kernel_hash=sha(b/'kernel'); oldbase_hash=sha(oldbase)
assert kernel_hash==base['kernel_sha256']=='079641fe41cd375920322b3982319a0b82a48f9b028397952d0d828311d8635f'
assert oldbase_hash==base['baseline_sha256']=='12ee37c1ecbd4b9cd8cb34a93b6885c1c3b836ff786a70774a716ccb4db313d5'
server_source=l/'hol-decoder-graph-union09-warm-server.ml'
assert sha(server_source)=='d563ee91e524233722569aef28012358fcde8c261b8c8cf40d1d61f191aea5c8'
def identity():
 assert sha(boot)==j['bootstrap_checkpoint_sha256']
 assert int((b/'decoder-graph-union08-server.pid').read_text())==parent
 assert int((proc/'stat').read_text().rsplit(')',1)[1].split()[19])==14269248
 assert (proc/'cmdline').read_bytes().replace(b'\0',b' ').decode()==base['parent_identity']['command']
 assert sha(r/base['parent_identity_receipt'])==base['parent_identity_receipt_sha256']
 assert sha(b/'kernel')==kernel_hash and sha(oldbase)==oldbase_hash
 for ext,key in [('.ml','server_source_sha256'),('.cmo','server_object_sha256'),('.cmi','server_interface_sha256')]:
  assert sha(Path('/tmp/conleche-decoder-graph-union08')/('decoder_graph_union08_server'+ext))==base[key]
def idle():
 identity()
 assert all(not(t/'children').read_text().strip() for t in(proc/'task').iterdir())
 assert not(b/'decoder-graph-union08-active.pid').exists()
 assert (b/'decoder-graph-union08-debug.log').read_text().rstrip().endswith('[DECODER GRAPH UNION08 DEBUG READY]')
def verify():
 assert sha(p)=='7dc928ff9937ac32d154c321929bdf99f7e0e76a39660b66830c53f8ac0e13f8'
 for e in j['entries']:
  for key in ['source','object','interface']:assert sha(Path(e[key]))==e[key+'_sha256'],(e['unit'],key)
  for origin in e['origins']:
   assert sha(r/origin['receipt'])==origin['receipt_sha256']
   assert sha(r/origin['kernel_log'])==origin['kernel_log_sha256']
 for v in j['verifiers']:
  assert sha(r/v['path'])==v['sha256']
  if 'checkpoint'in v:assert sha(r/v['checkpoint'])==v['checkpoint_sha256']
 assert sha(server_source)=='d563ee91e524233722569aef28012358fcde8c261b8c8cf40d1d61f191aea5c8'
idle();verify()
available=lambda:int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0])
assert available()>=2097152,'Prelaunch memory floor'
d.mkdir(exist_ok=True);srv=d/'decoder_graph_union09_server.ml'
assert not srv.exists() and not(b/'decoder-graph-union09-server.pid').exists()
srv.write_bytes(server_source.read_bytes())
stdlib=subprocess.check_output(['ocamlc','-where'],text=True).strip()
subprocess.run(['ocamlc','-g','-I',stdlib+'/unix','-I',stdlib+'/dynlink','-c',str(srv)],check=True)
idle();verify();minimum=available();assert minimum>=2097152,'Prequeue memory floor'
log=b/'decoder-graph-union08-debug.log';offset=log.stat().st_size;seen='';start=time.monotonic();peak=0
with(b/'decoder-graph-union08-queue').open('w')as f:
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
 if '[DECODER GRAPH UNION08 DEBUG READY]'in seen:break
 a=available();minimum=min(minimum,a)
 if time.monotonic()-start>180 or a<2097152:
  stop_identified_child();seen+='\n[GRAPH UNION09 WARM GUARD STOP] '+json.dumps({'elapsed_seconds':round(time.monotonic()-start,2),'available_kib':a})+'\n';break
 active=b/'decoder-graph-union08-active.pid'
 if active.exists():
  try:
   pid=int(active.read_text());status=Path('/proc/'+str(pid)+'/status').read_text()
   assert int(status.split('PPid:')[1].split()[0])==parent
   rss=int(status.split('VmRSS:')[1].split()[0]);peak=max(peak,rss)
   if rss>1048576:
    stop_identified_child();seen+='\n[GRAPH UNION09 WARM GUARD STOP] rss='+str(rss)+'\n';break
  except(FileNotFoundError,ProcessLookupError,IndexError):pass
 time.sleep(.1)
elapsed=round(time.monotonic()-start,2)
passed=all(s in seen for s in ['[DECODER GRAPH UNION08 DEBUG PASS]','[DECODER GRAPH UNION08 DEBUG READY]','[DECODER GRAPH UNION09 SERVER STARTED]']) and not any(s in seen for s in ['GUARD STOP','DEBUG FAIL','Exception','Fatal error'])
target=l/'hol-decoder-graph-union09-warm-target.log';assert not target.exists()
target.write_text('[GRAPH UNION09 WARM] '+json.dumps({'seconds':elapsed,'peak_kib':peak,'minimum_available_kib':minimum,'passed':passed})+'\n'+seen)
for _ in range(100):
 if not(b/'decoder-graph-union08-active.pid').exists() and not(proc/'task'/str(parent)/'children').read_text().strip():break
 time.sleep(.1)
idle();print('ACTUAL OLD CHILD EXIT',passed,elapsed,peak,minimum,flush=True)
assert passed,'Stopped attempt preserved'
verify()
for _ in range(100):
 nlog=b/'decoder-graph-union09-debug.log'
 if (b/'decoder-graph-union09-server.pid').exists() and Path('/tmp/hol-decoder-graph-union09-baseline-units.txt').exists() and nlog.exists() and '[DECODER GRAPH UNION09 DEBUG READY]'in nlog.read_text():break
 time.sleep(.1)
pid=int((b/'decoder-graph-union09-server.pid').read_text());np=Path('/proc')/str(pid)
assert pid!=parent and np.exists() and (np/'cmdline').read_bytes()==(proc/'cmdline').read_bytes()
units=Path('/tmp/hol-decoder-graph-union09-baseline-units.txt').read_text().split()
assert set(units)==oldunits|{e['unit'] for e in j['entries']}|{'Decoder_graph_union09_server'}
assert not(b/'decoder-graph-union09-active.pid').exists() and all(not(t/'children').read_text().strip()for t in(np/'task').iterdir())
assert (b/'decoder-graph-union09-debug.log').read_text().rstrip().endswith('[DECODER GRAPH UNION09 DEBUG READY]')
for old in [65087,63839,57422,56082,69332,76218,81422,88678,94536,84844,80763,75021,65688,53134,42205,7771,10037,13645,18454,24831,28657,33205,40137,44838,49640,54553,parent]:assert Path('/proc/'+str(old)).exists()
for e in j['entries']:
 for th in e['exports']:assert re.search(r'VERIFIED\] '+re.escape(th)+r'\b',seen),th
ident={'pid':pid,'start_ticks':int((np/'stat').read_text().rsplit(')',1)[1].split()[19]),'command':(np/'cmdline').read_bytes().replace(b'\0',b' ').decode()}
ip=l/'hol-decoder-graph-union09-identity.json';assert not ip.exists();ip.write_text(json.dumps(ident,indent=2)+'\n')
out={'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'passed exact sealed graph union stage 09 warm extension','lineage_limit':j['lineage_limit'],'scope':'Stage 9 replays only 29 previously sealed dependency sources with 42 exports. This exact subset is measured separately. Historical timing references are in the exact preflight; unchanged180s guard applies with no inferred runtime bound. Fresh accepted-pass fifth-law endpoint, later staged union, complete GraphRecKit and final inductive/declaration fold remain open. No fresh theorem is loaded and all guards/parents are retained.','parent_pid':pid,'parent_identity':ident,'parent_identity_receipt':str(ip.relative_to(r)),'parent_identity_receipt_sha256':sha(ip),'parent_rss_kib':int((np/'status').read_text().split('VmRSS:')[1].split()[0]),'elapsed_seconds':elapsed,'peak_rss_kib':peak,'minimum_available_kib':minimum,'baseline_units':units,'baseline_sha256':sha(Path('/tmp/hol-decoder-graph-union09-baseline-units.txt')),'kernel_sha256':kernel_hash,'loaded_additions':[e['unit']for e in j['entries']],'source_receipts':j['entries'],'bootstrap_checkpoint':j['bootstrap_checkpoint'],'bootstrap_checkpoint_sha256':j['bootstrap_checkpoint_sha256'],'preflight_sha256':sha(p),'log':str(target.relative_to(r)),'log_sha256':sha(target),'server_source_sha256':sha(srv),'server_object_sha256':sha(srv.with_suffix('.cmo')),'server_interface_sha256':sha(srv.with_suffix('.cmi')),'helper_sha256':sha(Path(__file__)),'resource_limits':{'timeout_seconds':180,'rss_kib':1048576,'minimum_available_kib':2097152}}
cp=l/'hol-decoder-graph-union09-warm-checkpoint.json';assert not cp.exists();cp.write_text(json.dumps(out,indent=2)+'\n')
print('SEALED GRAPH UNION09',pid,len(units),elapsed,sha(cp),flush=True)
