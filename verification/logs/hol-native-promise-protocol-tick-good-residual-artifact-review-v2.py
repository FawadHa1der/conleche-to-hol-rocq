"""Read-only actual source9 artifacts/ABI and old exact-auditor compatibility check.
No source/control compilation, HOL initialization, FIFO access or process action.
"""
from pathlib import Path
import argparse,hashlib,importlib.util,json,re,subprocess
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def load(p):return json.loads(Path(p).read_text())
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);args=ap.parse_args();out=Path(args.output);assert not out.exists()
oldp=L/'hol-native-promise-protocol-build-attempt8-checkpoint.json';newp=L/'hol-native-promise-protocol-build-attempt9-checkpoint.json';wp=L/'hol-native-promise-protocol-build-attempt9-wrapper.json'
assert sha(oldp)=='74b8c88b4c72f2cf4d433bbf97b85a5fe92838139c8211e4c639e29e1e685787'and sha(newp)=='9d298897d055385ff42022aba1d40f037a2cc622403aefde578531025032a09f'and sha(wp)=='3bad9697a9e511a7021a4ad6af2b071374b83ff16720ca2d9afe3d7192e6db59'
old=load(oldp);new=load(newp);w=load(wp)
assert w['helper_exit_code']==0 and w['helper_reaped']and w['raw_checkpoint_sha256']==w['durable_checkpoint_sha256']==sha(newp)
assert sha(w['raw_checkpoint'])==sha(newp)and sha(w['stdoutstderr'])==w['stdoutstderr_sha256']
assert new['status']=='native_promise_protocol_source_built_not_executed'and new['kernel_or_session_not_executed']and new['native_live_retained']==14
assert len(new['commands'])==len(new['new_source_outputs'])==1
cmd=new['commands'][0];assert cmd['passed']and cmd['exit_code']==0 and cmd['remaining_group']==cmd['cleanup']==[]and cmd['guard_stop']is None and cmd['exception']is None
assert cmd['prelaunch_free_floor_kib']==6291456 and cmd['group_rss_cap_kib']==1048576 and cmd['deadline_seconds']==30 and cmd['minimum_free_kib']>=2097152 and cmd['minimum_free_percent']>=20
assert new['failed_boundary_readback_sha256']=='e04bfaea60548d9359c468d41cc949c777d51e82624d2826533cb111e394e833'and sha(new['failed_boundary_readback'])==new['failed_boundary_readback_sha256']
for receipt in [old,new]:
 for f,h in receipt['artifacts'].items():assert sha(f)==h
v0=old['new_source_outputs'][0];v1=new['new_source_outputs'][0]
for v in [v0,v1]:
 for k in ['source','cmo','cmi']:assert sha(v[k])==v[k+'_sha256']
 assert Path(v['compiled_source']).read_bytes()==Path(v['source']).read_bytes()
assert v0['unit']==v1['unit']=='Source_actual_promise_protocol'
planp=L/'hol-native-promise-protocol-tick-good-residual-plan-v1.json';assert sha(planp)=='9f7067e4527293e50f6f2c5d721e61b1ca9324cc669ec47cdeb3db1327c9da7c';plan=load(planp)
original=Path(v0['source']).read_text();text=Path(v1['source']).read_text()
assert original.count(plan['old_target_block'])==1 and text==original.replace(plan['old_target_block'],plan['new_target_block'],1)
terms=re.compile(r'(?m)^let (SOURCE_\w+) = prove\s*\(\s*`([^`]*)`')
assert terms.findall(text)==terms.findall(original)and len(terms.findall(text))==21
assert 'MESON_TAC'not in plan['new_target_block']and plan['other20_tactics_and_definitions_and21_stage_labels_byte_unchanged']
assert plan['new_target_block']==plan['old_target_block'][:-3]+plan['inserted_identity_tactic']+');;'
assert plan['all_original_tactic_steps_preserved_in_order']and plan['all21_literal_statement_strings_unchanged']

base=load(L/'hol-native-promise-protocol-build-proposal-v4.json');expected=base['expected_interface_crcs'];pat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M)
spec=importlib.util.spec_from_file_location('reader',base['object_reader']);reader=importlib.util.module_from_spec(spec);spec.loader.exec_module(reader)
comparisons=0;actual=[]
for v in [v0,v1]:
 raw=Path(v['cmo']).read_bytes();desc=reader.unit(reader.Decoder(raw[int.from_bytes(raw[12:16],'big'):]).decode());assert desc==v['descriptor']
 required=['Hol_fast','Stdlib','Stdlib__List','Stdlib__Printf']if v is v0 else ['Hol_fast','Stdlib','Stdlib__Format','Stdlib__List','Stdlib__Printf']
 assert desc['required_initializers']==desc['relocation_get_compunits']==required
 assert set(required)<=set(base['new_sources'][0]['available_globals'])
 for kind in ['cmo','cmi']:
  p=Path(v[kind]);t=subprocess.check_output([base['ocamlobjinfo'],str(p)],text=True,timeout=15);assert t==Path(str(p)+'.objinfo.txt').read_text();imports={n:h for h,n in pat.findall(t)}
  assert imports[v['unit']]==v['self_crc']
  if kind=='cmo':assert imports==v['imports']
  for n,h in imports.items():
   if n!=v['unit']:assert expected[n]==h;comparisons+=1
 actual.append(dict(unit=v['unit'],source_sha256=v['source_sha256'],cmo_sha256=v['cmo_sha256'],cmi_sha256=v['cmi_sha256'],self_crc=v['self_crc'],descriptor=desc))
changed={k:dict(before=v0['imports'].get(k),after=v1['imports'].get(k))for k in set(v0['imports'])|set(v1['imports'])if v0['imports'].get(k)!=v1['imports'].get(k)}
assert set(changed)=={'Source_actual_promise_protocol'}and v0['self_crc']!=v1['self_crc']
cp=L/'hol-native-promise-protocol-controls-v6-build-attempt1-checkpoint.json';assert sha(cp)=='187b2ed33e6d2cded4424008c21fb5df6185d6715e62602529ac9322b1f53b6f';control=next(x for x in load(cp)['new_source_outputs']if x['unit']=='Native_promise_protocol_export_audit')
for k in ['source','cmo','cmi']:assert sha(control[k])==control[k+'_sha256']
info=subprocess.check_output([base['ocamlobjinfo'],control['cmo']],text=True,timeout=15);imports={n:h for h,n in pat.findall(info)}
assert imports==control['imports']and imports['Source_actual_promise_protocol']==v0['self_crc']and imports['Source_actual_promise_protocol']!=v1['self_crc']
assert control['cmo_sha256']=='9ad1c190a2228c436aabab3f7ef02febe70449bd2c25571b48933c86773fe190'
result=dict(status='actual_residual_tick_good_source_compiled_auditor_reuse_incompatible',reviewer_sha256=sha(__file__),source_build_receipt_sha256=sha(newp),wrapper_sha256=sha(wp),all_compiler_helper_exits_reaped=True,remaining_compiler_group=[],no_initializer_or_new_theorem=True,actual_source_artifacts=actual,external_import_crc_comparisons=comparisons,only_source_self_crc_changed_in_import_map=changed,all21_statements_byte_unchanged=True,only_tick_good_identity_diagnostic_added=True,all_original_tactic_steps_preserved=True,other20_tactics_and21_labels_unchanged=True,target_has_no_MESON=True,existing_auditor_cmo_sha256=control['cmo_sha256'],existing_auditor_source_import_crc=imports['Source_actual_promise_protocol'],new_source_self_crc=v1['self_crc'],existing_auditor_compatible=False,exact_auditor_source_can_be_recompiled_but_not_old_object_reused=True,fresh_admission_and_server_nonce_paths_still_required=True,no_crc_bypass_or_interface_substitution=True,no_new_control_compile_or_proof_grant=True,current14_boundary_sha256=new['failed_boundary_readback_sha256'],source_compile_limits=dict(prelaunch6291456KiB=True,group1048576KiB=True,live2097152KiB=True,live20percent=True,deadline30s=True))
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(dict(status=result['status'],output=str(out),sha256=sha(out)),indent=2))
