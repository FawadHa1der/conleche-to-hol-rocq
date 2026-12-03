"""Replay only the exact 53 sealed dependency units; no fresh theorem."""
from pathlib import Path
import datetime, hashlib, json, os, re, signal, subprocess, time

r=Path('/work/port'); b=Path('/tmp/conleche-field-debug'); l=r/'verification/logs'
d=Path('/tmp/conleche-decoder-graph-union06a'); sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
p=l/'hol-decoder-graph-union06a-preflight.json'
assert sha(p)=='ac3418c624ae4dc9a2f819b330cad42d08c0f5486777d13eeafef80f4f31ddfe'
j=json.loads(p.read_text()); boot=r/j['bootstrap_checkpoint']; base=json.loads(boot.read_text())
assert sha(boot)==j['bootstrap_checkpoint_sha256']=='1a7f35f108fcc4960f6c5f76ad0c207fe8f3c2d542be4efe5b193587d4f8c19d'
assert len(j['entries'])==53 and sum(len(e['exports']) for e in j['entries'])==111
assert len({e['unit'] for e in j['entries']})==53
assert [e['unit']for e in j['entries']]==['Source_target_abs_bindings', 'Source_target_abs_reading', 'Source_target_full_formers', 'Source_target_former_context', 'Source_target_parameter_bindings', 'Source_target_canon_reading', 'Source_target_parameter_reading', 'Source_target_parameter_good', 'Source_target_parameter_weak', 'Source_target_class_weak', 'Source_stored_parameter_equality', 'Source_target_class_fitted_readings', 'Set_model_nested_kit', 'Set_model_nested_calls', 'Set_model_nested_step', 'Set_model_nested_depth', 'Source_stored_parameter_any_base', 'Source_stored_fitted_base_transport', 'Source_class_frame_compatibility', 'Source_stored_candidate_equal', 'Source_stored_carrier_base_fit', 'Source_class_compatible_decode', 'Source_graph_caller_tag', 'Source_checked_class_tag', 'Source_candidate_hole_admissible', 'Source_candidate_hole_prefix', 'Source_target_class_bounded_readings', 'Source_generated_domain_reading', 'Source_k53_argument_domains', 'Source_partial_spine', 'Source_positivity_leaf_path_reading', 'Source_positivity_path_arguments', 'Source_k53_normalized_arguments', 'Source_positivity_leaf_occurrence', 'Source_positivity_generated_active_leaf', 'Source_positivity_generated_candidate_leaf', 'Source_positivity_opened_path', 'Source_positivity_opened_path_typing', 'Source_positivity_typed_leaf_application', 'Source_positivity_generated_typed_leaf', 'Source_positivity_field_origin', 'Source_restored_telescope_opening', 'Source_generated_normalized_domains', 'Source_positivity_stack_bindings', 'Source_positivity_node_index_domains', 'Source_positivity_node_pinned_ok', 'Source_block_seed_parameter_shape', 'Source_block_root_class_comparison', 'Source_k53_restored_class_name', 'Source_positivity_k53_restored_head', 'Source_positivity_k53_key_names', 'Source_positivity_graph_relation', 'Source_hole_leaf_descent']
assert 'Source_fitted_actual_pass_graph_induction'not in [e['unit']for e in j['entries']]
parent=base['parent_pid']; assert parent==j['parent_pid']==33205
proc=Path('/proc')/str(parent); oldbase=Path('/tmp/hol-decoder-graph-union05-baseline-units.txt')
oldunits=set(base['baseline_units']); assert oldunits==set(oldbase.read_text().split())
assert not oldunits.intersection(e['unit'] for e in j['entries'])
kernel_hash=sha(b/'kernel'); oldbase_hash=sha(oldbase)
assert kernel_hash==base['kernel_sha256']=='079641fe41cd375920322b3982319a0b82a48f9b028397952d0d828311d8635f'
assert oldbase_hash==base['baseline_sha256']=='31d872f82236ff269e573f1da6f1c26721f0c4ca4706fda72ec3108eb5bd8a3e'
server_source=l/'hol-decoder-graph-union06a-warm-server.ml'
assert sha(server_source)=='8d4872e4e2b0c739dcc905cb5c31039fad45f3e24e92f818bc04c9a02d71e593'
def identity():
 assert sha(boot)==j['bootstrap_checkpoint_sha256']
 assert int((b/'decoder-graph-union05-server.pid').read_text())==parent
 assert int((proc/'stat').read_text().rsplit(')',1)[1].split()[19])==14023419
 assert (proc/'cmdline').read_bytes().replace(b'\0',b' ').decode()==base['parent_identity']['command']
 assert sha(r/base['parent_identity_receipt'])==base['parent_identity_receipt_sha256']
 assert sha(b/'kernel')==kernel_hash and sha(oldbase)==oldbase_hash
 for ext,key in [('.ml','server_source_sha256'),('.cmo','server_object_sha256'),('.cmi','server_interface_sha256')]:
  assert sha(Path('/tmp/conleche-decoder-graph-union05')/('decoder_graph_union05_server'+ext))==base[key]
def idle():
 identity()
 assert all(not(t/'children').read_text().strip() for t in(proc/'task').iterdir())
 assert not(b/'decoder-graph-union05-active.pid').exists()
 assert (b/'decoder-graph-union05-debug.log').read_text().rstrip().endswith('[DECODER GRAPH UNION05 DEBUG READY]')
def verify():
 assert sha(p)=='ac3418c624ae4dc9a2f819b330cad42d08c0f5486777d13eeafef80f4f31ddfe'
 for e in j['entries']:
  for key in ['source','object','interface']:assert sha(Path(e[key]))==e[key+'_sha256'],(e['unit'],key)
  for origin in e['origins']:
   assert sha(r/origin['receipt'])==origin['receipt_sha256']
   assert sha(r/origin['kernel_log'])==origin['kernel_log_sha256']
 for v in j['verifiers']:
  assert sha(r/v['path'])==v['sha256']
  if 'checkpoint'in v:assert sha(r/v['checkpoint'])==v['checkpoint_sha256']
 assert sha(server_source)=='8d4872e4e2b0c739dcc905cb5c31039fad45f3e24e92f818bc04c9a02d71e593'
idle();verify()
available=lambda:int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0])
assert available()>=2097152,'Prelaunch memory floor'
d.mkdir(exist_ok=True);srv=d/'decoder_graph_union06a_server.ml'
assert not srv.exists() and not(b/'decoder-graph-union06a-server.pid').exists()
srv.write_bytes(server_source.read_bytes())
stdlib=subprocess.check_output(['ocamlc','-where'],text=True).strip()
subprocess.run(['ocamlc','-g','-I',stdlib+'/unix','-I',stdlib+'/dynlink','-c',str(srv)],check=True)
idle();verify();minimum=available();assert minimum>=2097152,'Prequeue memory floor'
log=b/'decoder-graph-union05-debug.log';offset=log.stat().st_size;seen='';start=time.monotonic();peak=0
with(b/'decoder-graph-union05-queue').open('w')as f:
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
 if '[DECODER GRAPH UNION05 DEBUG READY]'in seen:break
 a=available();minimum=min(minimum,a)
 if time.monotonic()-start>180 or a<2097152:
  stop_identified_child();seen+='\n[GRAPH UNION06A WARM GUARD STOP] '+json.dumps({'elapsed_seconds':round(time.monotonic()-start,2),'available_kib':a})+'\n';break
 active=b/'decoder-graph-union05-active.pid'
 if active.exists():
  try:
   pid=int(active.read_text());status=Path('/proc/'+str(pid)+'/status').read_text()
   assert int(status.split('PPid:')[1].split()[0])==parent
   rss=int(status.split('VmRSS:')[1].split()[0]);peak=max(peak,rss)
   if rss>1048576:
    stop_identified_child();seen+='\n[GRAPH UNION06A WARM GUARD STOP] rss='+str(rss)+'\n';break
  except(FileNotFoundError,ProcessLookupError,IndexError):pass
 time.sleep(.1)
elapsed=round(time.monotonic()-start,2)
passed=all(s in seen for s in ['[DECODER GRAPH UNION05 DEBUG PASS]','[DECODER GRAPH UNION05 DEBUG READY]','[DECODER GRAPH UNION06A SERVER STARTED]']) and not any(s in seen for s in ['GUARD STOP','DEBUG FAIL','Exception','Fatal error'])
target=l/'hol-decoder-graph-union06a-warm-target.log';assert not target.exists()
target.write_text('[GRAPH UNION06A WARM] '+json.dumps({'seconds':elapsed,'peak_kib':peak,'minimum_available_kib':minimum,'passed':passed})+'\n'+seen)
for _ in range(100):
 if not(b/'decoder-graph-union05-active.pid').exists() and not(proc/'task'/str(parent)/'children').read_text().strip():break
 time.sleep(.1)
idle();print('ACTUAL OLD CHILD EXIT',passed,elapsed,peak,minimum,flush=True)
assert passed,'Stopped attempt preserved'
verify()
for _ in range(100):
 nlog=b/'decoder-graph-union06a-debug.log'
 if (b/'decoder-graph-union06a-server.pid').exists() and Path('/tmp/hol-decoder-graph-union06a-baseline-units.txt').exists() and nlog.exists() and '[DECODER GRAPH UNION06A DEBUG READY]'in nlog.read_text():break
 time.sleep(.1)
pid=int((b/'decoder-graph-union06a-server.pid').read_text());np=Path('/proc')/str(pid)
assert pid!=parent and np.exists() and (np/'cmdline').read_bytes()==(proc/'cmdline').read_bytes()
units=Path('/tmp/hol-decoder-graph-union06a-baseline-units.txt').read_text().split()
assert set(units)==oldunits|{e['unit'] for e in j['entries']}|{'Decoder_graph_union06a_server'}
assert not(b/'decoder-graph-union06a-active.pid').exists() and all(not(t/'children').read_text().strip()for t in(np/'task').iterdir())
assert (b/'decoder-graph-union06a-debug.log').read_text().rstrip().endswith('[DECODER GRAPH UNION06A DEBUG READY]')
for old in [65087,63839,57422,56082,69332,76218,81422,88678,94536,84844,80763,75021,65688,53134,42205,7771,10037,13645,18454,24831,28657,33205,parent]:assert Path('/proc/'+str(old)).exists()
for e in j['entries']:
 for th in e['exports']:assert re.search(r'VERIFIED\] '+re.escape(th)+r'\b',seen),th
ident={'pid':pid,'start_ticks':int((np/'stat').read_text().rsplit(')',1)[1].split()[19]),'command':(np/'cmdline').read_bytes().replace(b'\0',b' ').decode()}
ip=l/'hol-decoder-graph-union06a-identity.json';assert not ip.exists();ip.write_text(json.dumps(ident,indent=2)+'\n')
out={'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'passed exact sealed graph union stage 06a warm extension','lineage_limit':j['lineage_limit'],'scope':'Split stage 06a replays only 53 previously sealed dependency sources with 111 exports. This exact subset is measured separately. Historical timing references are in the exact preflight; unchanged180s guard applies with no inferred runtime bound. Fresh accepted-pass fifth-law endpoint, later staged union, complete GraphRecKit and final inductive/declaration fold remain open. No fresh theorem is loaded and all guards/parents are retained.','parent_pid':pid,'parent_identity':ident,'parent_identity_receipt':str(ip.relative_to(r)),'parent_identity_receipt_sha256':sha(ip),'parent_rss_kib':int((np/'status').read_text().split('VmRSS:')[1].split()[0]),'elapsed_seconds':elapsed,'peak_rss_kib':peak,'minimum_available_kib':minimum,'baseline_units':units,'baseline_sha256':sha(Path('/tmp/hol-decoder-graph-union06a-baseline-units.txt')),'kernel_sha256':kernel_hash,'loaded_additions':[e['unit']for e in j['entries']],'source_receipts':j['entries'],'bootstrap_checkpoint':j['bootstrap_checkpoint'],'bootstrap_checkpoint_sha256':j['bootstrap_checkpoint_sha256'],'preflight_sha256':sha(p),'log':str(target.relative_to(r)),'log_sha256':sha(target),'server_source_sha256':sha(srv),'server_object_sha256':sha(srv.with_suffix('.cmo')),'server_interface_sha256':sha(srv.with_suffix('.cmi')),'helper_sha256':sha(Path(__file__)),'resource_limits':{'timeout_seconds':180,'rss_kib':1048576,'minimum_available_kib':2097152}}
cp=l/'hol-decoder-graph-union06a-warm-checkpoint.json';assert not cp.exists();cp.write_text(json.dumps(out,indent=2)+'\n')
print('SEALED GRAPH UNION06A',pid,len(units),elapsed,sha(cp),flush=True)
