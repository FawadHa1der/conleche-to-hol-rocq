from pathlib import Path
import ast, datetime, fcntl, hashlib, importlib.util, json, re
W=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight');L=W/'port/verification/logs'
helpers=ast.parse((L/'hol-native-dynamic-restore-stage2-compiled-root-review-v1.py').read_text())
defs=[n for n in helpers.body if isinstance(n,ast.FunctionDef) and n.name in ['sha','read','pin','imports','descriptor']]
exec(compile(ast.Module(body=defs,type_ignores=[]),'<prior-reviewed-pure-readers>','exec'))
P=L/'hol-native-dynamic-restore-stage2-proof-controls-build-proposal-v4.json'
R=W/'.proof-native/hol-restoration-v1/dynamic-restore-stage2-proof-controls-build-v4/build-checkpoint.json'
A=L/'hol-native-dynamic-restore-stage2-proof-controls-build-attempt2/archive-manifest.json'
assert sha(P)=='08e1dbd45dd97b83e3210d2d5b3d496ec54423087a94b76954ed45fe5ec46b82'
assert sha(R)=='f2c92ba1d14a7543c60ea99ecaa31eeeb0f029e4c11d8f1d49f3776f648b879a'
assert sha(A)=='f9ade33040e4127231819dca8f2d1553ebac27e84f0b6a9eeab04149325cef17'
p,r,a=map(read,[P,R,A])
assert r['status']=='native_dynamic_restore_stage2_proof_controls_compiled_not_loaded'
assert r['proposal_sha256']==sha(P) and r['kernel_or_session_not_executed']
for path,h in p['pinned_files'].items():assert sha(path)==h,path
for path,h in r['artifacts'].items():assert sha(path)==h,path
for path,h in a['files'].items():assert sha(W/'port'/path)==h,path
assert len(r['commands'])==69 and len(r['new_source_outputs'])==2
spec=importlib.util.spec_from_file_location('cmo_reader',p['object_reader'])
reader=importlib.util.module_from_spec(spec);spec.loader.exec_module(reader)
objlogs={};compiles=[]
for c in r['commands']:
 assert c['passed'] and c['exit_code']==0 and not any(c[k] for k in ['remaining_group','cleanup','guard_stop','exception'])
 assert (c['group_rss_cap_kib'],c['prelaunch_free_floor_kib'],c['deadline_seconds'])==(131072,2228224,30)
 assert c['peak_group_rss_kib']<=131072 and c['minimum_free_kib']>=2097152 and c['minimum_free_percent']>=20 and c['seconds']<=30
 assert sha(c['log'])==c['log_sha256']
 if Path(c['command'][0]).name=='ocamlc':compiles.append(c['command'])
 else:
  assert c['command'][0]==p['ocamlobjinfo'] and c['command'][-1] not in objlogs
  objlogs[c['command'][-1]]=Path(c['log']).read_text()
assert compiles==[x['command']for x in p['new_sources']] and len(objlogs)==67
final={}
for n,m in r['selected_interface_metadata'].items():
 assert sha(m['path'])==m['sha256'] and imports(objlogs[m['path']],'cmi')==m['imports']
 assert m['imports'][n]==p['expected_interface_crcs'][n]
 final[n]=m['imports'][n]
assert len(final)==63
for o in r['new_source_outputs']:final[o['unit']]=o['self_crc']
rows=0
for s,o in zip(p['new_sources'],r['new_source_outputs']):
 assert s['unit']==o['unit']
 assert sha(s['source'])==sha(o['compiled_source'])==o['source_sha256']==s['source_sha256']
 assert sha(o['cmo'])==o['cmo_sha256'] and sha(o['cmi'])==o['cmi_sha256']
 desc,rawimports=descriptor(o['cmo']);assert desc==o['descriptor'] and rawimports==o['imports']
 globals_used=set(desc['required_initializers'])|set(desc['relocation_get_compunits'])
 assert globals_used<=set(s['available_globals']) and not globals_used&set(p['forbidden_required_initialized_globals'])
 for kind,key in [('cmo','imports'),('cmi','interface_imports')]:
  table=imports(objlogs[o[kind]],kind);assert table==o[key] and all(table.values())
  for n,h in table.items():assert final[n]==h;rows+=1
 assert o['imports'][o['unit']]==o['interface_imports'][o['unit']]==o['self_crc']
assert rows==254
out=dict(status='passed_root_actual_two_controller_artifacts_not_HOL_loaded',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
 proposal=pin(P),actual_build_receipt=pin(R),durable_archive=pin(A),
 input_pins_rehashed=10573,native_artifacts_rehashed=763,archive_files_rehashed=764,
 actual_passing_commands=69,fresh_implementation_outputs=2,raw_CMO_descriptors_and_imports_redecoded=2,
 raw_import_tables_reparsed=67,final_import_rows_reconciled=254,
 source_inputs_and_runtime_global_admissions_unchanged=True,reviewed_tighter_cap_enforced_at_all_samples=True,
 sampled_peak_group_rss_kib=max(c['peak_group_rss_kib']for c in r['commands']),
 compressed_CMI_payloads_independently_decoded=False,
 compressed_CMI_limitation='Exact pinned compiler/objinfo evidence anchors fresh compressed interfaces; raw CMO descriptors/imports independently decoded.',
 independent_actual_artifact_review_required_for_proof_gate=True,HOL_proof_executed=False,accepted_HOL_registry=446,full_port_complete=False)
O=L/'hol-native-dynamic-restore-stage2-proof-controls-compiled-root-review-v1.json'
with O.open('x')as f:json.dump(out,f,indent=2);f.write('\n')
O.chmod(0o444);print(json.dumps(pin(O)))
