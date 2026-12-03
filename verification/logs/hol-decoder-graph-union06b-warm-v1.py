"""Replay only the exact 52 sealed dependency units; no fresh theorem."""
from pathlib import Path
import datetime, hashlib, json, os, re, signal, subprocess, time

r=Path('/work/port'); b=Path('/tmp/conleche-field-debug'); l=r/'verification/logs'
d=Path('/tmp/conleche-decoder-graph-union06b'); sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
p=l/'hol-decoder-graph-union06b-preflight.json'
assert sha(p)=='7a32de64916ef1cc4a39580b6d8b1644c38f3ed0ce861201824ae48be67dfb07'
j=json.loads(p.read_text()); boot=r/j['bootstrap_checkpoint']; base=json.loads(boot.read_text())
assert sha(boot)==j['bootstrap_checkpoint_sha256']=='b1d98c15f8fb08830806af105f897f4aa47181f5feeabfa1e6a59f906e4b5fa5'
assert len(j['entries'])==52 and sum(len(e['exports']) for e in j['entries'])==85
assert len({e['unit'] for e in j['entries']})==52
assert [e['unit']for e in j['entries']]==['Source_positivity_group_holes', 'Source_positivity_root_hole_values', 'Source_positivity_reset_frames', 'Source_class_compatible_indices', 'Source_positivity_root_hole_descent', 'Source_nest_hole_image_prefix', 'Source_group_hole_image_exact', 'Source_positivity_owner_image_exact', 'Source_positivity_owner_opened_image', 'Source_positivity_child_owners', 'Source_positivity_group_readback_agreement', 'Source_positivity_selected_child_occurrence', 'Source_named_leaf_carrier', 'Source_positivity_descendant_key_frame', 'Source_positivity_named_descendant', 'Source_positivity_named_leaf_metadata', 'Source_positivity_executed_named_descendant', 'Source_positivity_child_hole_values', 'Source_positivity_child_admissible', 'Source_positivity_forest_child_admissible', 'Source_positivity_reset_admissible', 'Source_positivity_descendant_admissible', 'Source_positivity_fixed_index_space', 'Source_positivity_named_deeper_descent', 'Source_positivity_named_field_descent', 'Source_positivity_child_key_comparison', 'Source_positivity_k53_named_child_key', 'Source_checked_class_carrier', 'Source_restored_parameter_values', 'Source_restored_key_class_compatibility', 'Source_positivity_selected_root_occurrence', 'Source_positivity_instantiated_cache', 'Source_positivity_group_bindings', 'Source_positivity_binding_constructors', 'Source_positivity_binding_steps', 'Source_positivity_binding_containers', 'Source_positivity_binding_telescope', 'Source_positivity_binding_induction', 'Source_positivity_bound_seed_certificate', 'Source_matched_application_range', 'Source_restoration_erasure_congruence', 'Source_restored_application_replacement', 'Source_seed_prefix_shape', 'Source_seed_canonical_hole', 'Source_seed_argument_roundtrip', 'Source_seed_class_comparison', 'Source_block_seed_class_comparison', 'Source_generated_seed_occurrence', 'Source_block_seed_occurrence_match', 'Source_seed_frame_compatibility', 'Source_seed_occurrence_compatible', 'Source_block_seed_checked_tag']
assert 'Source_fitted_actual_pass_graph_induction'not in [e['unit']for e in j['entries']]
parent=base['parent_pid']; assert parent==j['parent_pid']==40137
proc=Path('/proc')/str(parent); oldbase=Path('/tmp/hol-decoder-graph-union06a-baseline-units.txt')
oldunits=set(base['baseline_units']); assert oldunits==set(oldbase.read_text().split())
assert not oldunits.intersection(e['unit'] for e in j['entries'])
kernel_hash=sha(b/'kernel'); oldbase_hash=sha(oldbase)
assert kernel_hash==base['kernel_sha256']=='079641fe41cd375920322b3982319a0b82a48f9b028397952d0d828311d8635f'
assert oldbase_hash==base['baseline_sha256']=='a7b778373f8b36ceb2714a41f0ac9f9e1e58f7d1b97023f70397fdb7ba612254'
server_source=l/'hol-decoder-graph-union06b-warm-server.ml'
assert sha(server_source)=='47b92946861e9cf3c993d1f1bc1b307c665d577bba1f590459ff07b0220a0163'
def identity():
 assert sha(boot)==j['bootstrap_checkpoint_sha256']
 assert int((b/'decoder-graph-union06a-server.pid').read_text())==parent
 assert int((proc/'stat').read_text().rsplit(')',1)[1].split()[19])==14087147
 assert (proc/'cmdline').read_bytes().replace(b'\0',b' ').decode()==base['parent_identity']['command']
 assert sha(r/base['parent_identity_receipt'])==base['parent_identity_receipt_sha256']
 assert sha(b/'kernel')==kernel_hash and sha(oldbase)==oldbase_hash
 for ext,key in [('.ml','server_source_sha256'),('.cmo','server_object_sha256'),('.cmi','server_interface_sha256')]:
  assert sha(Path('/tmp/conleche-decoder-graph-union06a')/('decoder_graph_union06a_server'+ext))==base[key]
def idle():
 identity()
 assert all(not(t/'children').read_text().strip() for t in(proc/'task').iterdir())
 assert not(b/'decoder-graph-union06a-active.pid').exists()
 assert (b/'decoder-graph-union06a-debug.log').read_text().rstrip().endswith('[DECODER GRAPH UNION06A DEBUG READY]')
def verify():
 assert sha(p)=='7a32de64916ef1cc4a39580b6d8b1644c38f3ed0ce861201824ae48be67dfb07'
 for e in j['entries']:
  for key in ['source','object','interface']:assert sha(Path(e[key]))==e[key+'_sha256'],(e['unit'],key)
  for origin in e['origins']:
   assert sha(r/origin['receipt'])==origin['receipt_sha256']
   assert sha(r/origin['kernel_log'])==origin['kernel_log_sha256']
 for v in j['verifiers']:
  assert sha(r/v['path'])==v['sha256']
  if 'checkpoint'in v:assert sha(r/v['checkpoint'])==v['checkpoint_sha256']
 assert sha(server_source)=='47b92946861e9cf3c993d1f1bc1b307c665d577bba1f590459ff07b0220a0163'
idle();verify()
available=lambda:int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0])
assert available()>=2097152,'Prelaunch memory floor'
d.mkdir(exist_ok=True);srv=d/'decoder_graph_union06b_server.ml'
assert not srv.exists() and not(b/'decoder-graph-union06b-server.pid').exists()
srv.write_bytes(server_source.read_bytes())
stdlib=subprocess.check_output(['ocamlc','-where'],text=True).strip()
subprocess.run(['ocamlc','-g','-I',stdlib+'/unix','-I',stdlib+'/dynlink','-c',str(srv)],check=True)
idle();verify();minimum=available();assert minimum>=2097152,'Prequeue memory floor'
log=b/'decoder-graph-union06a-debug.log';offset=log.stat().st_size;seen='';start=time.monotonic();peak=0
with(b/'decoder-graph-union06a-queue').open('w')as f:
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
 if '[DECODER GRAPH UNION06A DEBUG READY]'in seen:break
 a=available();minimum=min(minimum,a)
 if time.monotonic()-start>180 or a<2097152:
  stop_identified_child();seen+='\n[GRAPH UNION06B WARM GUARD STOP] '+json.dumps({'elapsed_seconds':round(time.monotonic()-start,2),'available_kib':a})+'\n';break
 active=b/'decoder-graph-union06a-active.pid'
 if active.exists():
  try:
   pid=int(active.read_text());status=Path('/proc/'+str(pid)+'/status').read_text()
   assert int(status.split('PPid:')[1].split()[0])==parent
   rss=int(status.split('VmRSS:')[1].split()[0]);peak=max(peak,rss)
   if rss>1048576:
    stop_identified_child();seen+='\n[GRAPH UNION06B WARM GUARD STOP] rss='+str(rss)+'\n';break
  except(FileNotFoundError,ProcessLookupError,IndexError):pass
 time.sleep(.1)
elapsed=round(time.monotonic()-start,2)
passed=all(s in seen for s in ['[DECODER GRAPH UNION06A DEBUG PASS]','[DECODER GRAPH UNION06A DEBUG READY]','[DECODER GRAPH UNION06B SERVER STARTED]']) and not any(s in seen for s in ['GUARD STOP','DEBUG FAIL','Exception','Fatal error'])
target=l/'hol-decoder-graph-union06b-warm-target.log';assert not target.exists()
target.write_text('[GRAPH UNION06B WARM] '+json.dumps({'seconds':elapsed,'peak_kib':peak,'minimum_available_kib':minimum,'passed':passed})+'\n'+seen)
for _ in range(100):
 if not(b/'decoder-graph-union06a-active.pid').exists() and not(proc/'task'/str(parent)/'children').read_text().strip():break
 time.sleep(.1)
idle();print('ACTUAL OLD CHILD EXIT',passed,elapsed,peak,minimum,flush=True)
assert passed,'Stopped attempt preserved'
verify()
for _ in range(100):
 nlog=b/'decoder-graph-union06b-debug.log'
 if (b/'decoder-graph-union06b-server.pid').exists() and Path('/tmp/hol-decoder-graph-union06b-baseline-units.txt').exists() and nlog.exists() and '[DECODER GRAPH UNION06B DEBUG READY]'in nlog.read_text():break
 time.sleep(.1)
pid=int((b/'decoder-graph-union06b-server.pid').read_text());np=Path('/proc')/str(pid)
assert pid!=parent and np.exists() and (np/'cmdline').read_bytes()==(proc/'cmdline').read_bytes()
units=Path('/tmp/hol-decoder-graph-union06b-baseline-units.txt').read_text().split()
assert set(units)==oldunits|{e['unit'] for e in j['entries']}|{'Decoder_graph_union06b_server'}
assert not(b/'decoder-graph-union06b-active.pid').exists() and all(not(t/'children').read_text().strip()for t in(np/'task').iterdir())
assert (b/'decoder-graph-union06b-debug.log').read_text().rstrip().endswith('[DECODER GRAPH UNION06B DEBUG READY]')
for old in [65087,63839,57422,56082,69332,76218,81422,88678,94536,84844,80763,75021,65688,53134,42205,7771,10037,13645,18454,24831,28657,33205,40137,parent]:assert Path('/proc/'+str(old)).exists()
for e in j['entries']:
 for th in e['exports']:assert re.search(r'VERIFIED\] '+re.escape(th)+r'\b',seen),th
ident={'pid':pid,'start_ticks':int((np/'stat').read_text().rsplit(')',1)[1].split()[19]),'command':(np/'cmdline').read_bytes().replace(b'\0',b' ').decode()}
ip=l/'hol-decoder-graph-union06b-identity.json';assert not ip.exists();ip.write_text(json.dumps(ident,indent=2)+'\n')
out={'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'passed exact sealed graph union stage 06b warm extension','lineage_limit':j['lineage_limit'],'scope':'Split stage 06b replays only 52 previously sealed dependency sources with 85 exports. This exact subset is measured separately. Historical timing references are in the exact preflight; unchanged180s guard applies with no inferred runtime bound. Fresh accepted-pass fifth-law endpoint, later staged union, complete GraphRecKit and final inductive/declaration fold remain open. No fresh theorem is loaded and all guards/parents are retained.','parent_pid':pid,'parent_identity':ident,'parent_identity_receipt':str(ip.relative_to(r)),'parent_identity_receipt_sha256':sha(ip),'parent_rss_kib':int((np/'status').read_text().split('VmRSS:')[1].split()[0]),'elapsed_seconds':elapsed,'peak_rss_kib':peak,'minimum_available_kib':minimum,'baseline_units':units,'baseline_sha256':sha(Path('/tmp/hol-decoder-graph-union06b-baseline-units.txt')),'kernel_sha256':kernel_hash,'loaded_additions':[e['unit']for e in j['entries']],'source_receipts':j['entries'],'bootstrap_checkpoint':j['bootstrap_checkpoint'],'bootstrap_checkpoint_sha256':j['bootstrap_checkpoint_sha256'],'preflight_sha256':sha(p),'log':str(target.relative_to(r)),'log_sha256':sha(target),'server_source_sha256':sha(srv),'server_object_sha256':sha(srv.with_suffix('.cmo')),'server_interface_sha256':sha(srv.with_suffix('.cmi')),'helper_sha256':sha(Path(__file__)),'resource_limits':{'timeout_seconds':180,'rss_kib':1048576,'minimum_available_kib':2097152}}
cp=l/'hol-decoder-graph-union06b-warm-checkpoint.json';assert not cp.exists();cp.write_text(json.dumps(out,indent=2)+'\n')
print('SEALED GRAPH UNION06B',pid,len(units),elapsed,sha(cp),flush=True)
