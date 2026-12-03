"""Read-only actual source8 artifacts/ABI and old exact-auditor compatibility check.
No source/control compilation, HOL initialization, FIFO access or process action.
"""
from pathlib import Path
import argparse,hashlib,importlib.util,json,re,subprocess
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def load(p):return json.loads(Path(p).read_text())
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);args=ap.parse_args();out=Path(args.output);assert not out.exists()
oldp=L/'hol-native-promise-protocol-build-attempt7-checkpoint.json';newp=L/'hol-native-promise-protocol-build-attempt8-checkpoint.json';wp=L/'hol-native-promise-protocol-build-attempt8-wrapper.json'
assert sha(oldp)=='7505da8e5d646078d733f262a450543b226a8da7e854be07d2610bf78cd9611a'and sha(newp)=='74b8c88b4c72f2cf4d433bbf97b85a5fe92838139c8211e4c639e29e1e685787'and sha(wp)=='8671ef454b0d09b1bc5f26413e459be01706b672946fec14f320ddac8c362b9f'
old=load(oldp);new=load(newp);w=load(wp)
assert w['helper_exit_code']==0 and w['helper_reaped']and w['raw_checkpoint_sha256']==w['durable_checkpoint_sha256']==sha(newp)
assert sha(w['raw_checkpoint'])==sha(newp)and sha(w['stdoutstderr'])==w['stdoutstderr_sha256']
assert new['status']=='native_promise_protocol_source_built_not_executed'and new['kernel_or_session_not_executed']and new['native_live_retained']==14
assert len(new['commands'])==len(new['new_source_outputs'])==1
cmd=new['commands'][0];assert cmd['passed']and cmd['exit_code']==0 and cmd['remaining_group']==cmd['cleanup']==[]and cmd['guard_stop']is None and cmd['exception']is None
assert cmd['prelaunch_free_floor_kib']==6291456 and cmd['group_rss_cap_kib']==1048576 and cmd['deadline_seconds']==30 and cmd['minimum_free_kib']>=2097152 and cmd['minimum_free_percent']>=20
assert new['failed_boundary_readback_sha256']=='e2f0441c7f2af34902ac6ace8997272d0a1305b3b4d84d2a38c34a51ba22564c'and sha(new['failed_boundary_readback'])==new['failed_boundary_readback_sha256']
for receipt in [old,new]:
 for f,h in receipt['artifacts'].items():assert sha(f)==h
v0=old['new_source_outputs'][0];v1=new['new_source_outputs'][0]
for v in [v0,v1]:
 for k in ['source','cmo','cmi']:assert sha(v[k])==v[k+'_sha256']
 assert Path(v['compiled_source']).read_bytes()==Path(v['source']).read_bytes()
assert v0['unit']==v1['unit']=='Source_actual_promise_protocol'
planp=L/'hol-native-promise-protocol-tick-good-direct-plan-v1.json';assert sha(planp)=='9fd160d92e0f47b06d7bd3b15b6de5167ac9bf68a37a7b6cb24d52022abff471';plan=load(planp)
original=Path(v0['source']).read_text();text=Path(v1['source']).read_text()
assert original.count(plan['old_target_block'])==1 and text==original.replace(plan['old_target_block'],plan['new_target_block'],1)
terms=re.compile(r'(?m)^let (SOURCE_\w+) = prove\s*\(\s*`([^`]*)`')
assert terms.findall(text)==terms.findall(original)and len(terms.findall(text))==21
assert 'MESON_TAC'not in plan['new_target_block']and plan['all_definitions_and_other20_tactics_and21_stage_labels_unchanged']

base=load(L/'hol-native-promise-protocol-build-proposal-v4.json');expected=base['expected_interface_crcs'];pat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M)
spec=importlib.util.spec_from_file_location('reader',base['object_reader']);reader=importlib.util.module_from_spec(spec);spec.loader.exec_module(reader)
comparisons=0;actual=[]
for v in [v0,v1]:
 raw=Path(v['cmo']).read_bytes();desc=reader.unit(reader.Decoder(raw[int.from_bytes(raw[12:16],'big'):]).decode());assert desc==v['descriptor']
 assert desc['required_initializers']==desc['relocation_get_compunits']==['Hol_fast','Stdlib','Stdlib__List','Stdlib__Printf']
 for kind in ['cmo','cmi']:
  p=Path(v[kind]);t=subprocess.check_output([base['ocamlobjinfo'],str(p)],text=True,timeout=15);assert t==Path(str(p)+'.objinfo.txt').read_text();imports={n:h for h,n in pat.findall(t)}
  assert imports[v['unit']]==v['self_crc']
  if kind=='cmo':assert imports==v['imports']
  for n,h in imports.items():
   if n!=v['unit']:assert expected[n]==h;comparisons+=1
 actual.append(dict(unit=v['unit'],source_sha256=v['source_sha256'],cmo_sha256=v['cmo_sha256'],cmi_sha256=v['cmi_sha256'],self_crc=v['self_crc'],descriptor=desc))
changed={k:dict(before=v0['imports'].get(k),after=v1['imports'].get(k))for k in set(v0['imports'])|set(v1['imports'])if v0['imports'].get(k)!=v1['imports'].get(k)}
assert set(changed)=={'Source_actual_promise_protocol'}and v0['self_crc']!=v1['self_crc']
cp=L/'hol-native-promise-protocol-controls-v5-build-attempt1-checkpoint.json';assert sha(cp)=='63180e77c53efdfb105d37944411f1f123026c9e625328b60b2d5a955e36f849';control=next(x for x in load(cp)['new_source_outputs']if x['unit']=='Native_promise_protocol_export_audit')
for k in ['source','cmo','cmi']:assert sha(control[k])==control[k+'_sha256']
info=subprocess.check_output([base['ocamlobjinfo'],control['cmo']],text=True,timeout=15);imports={n:h for h,n in pat.findall(info)}
assert imports==control['imports']and imports['Source_actual_promise_protocol']==v0['self_crc']and imports['Source_actual_promise_protocol']!=v1['self_crc']
assert control['cmo_sha256']=='94741dc22b98461b615bc48b6b7fede6a20e76bd1a5ed29c6d528c47c6e532cb'
result=dict(status='actual_direct_tick_good_source_compiled_auditor_reuse_incompatible',reviewer_sha256=sha(__file__),source_build_receipt_sha256=sha(newp),wrapper_sha256=sha(wp),all_compiler_helper_exits_reaped=True,remaining_compiler_group=[],no_initializer_or_new_theorem=True,actual_source_artifacts=actual,external_import_crc_comparisons=comparisons,only_source_self_crc_changed_in_import_map=changed,all21_statements_byte_unchanged=True,only_tick_good_tactic_changed=True,other20_tactics_and21_labels_unchanged=True,target_has_no_MESON=True,existing_auditor_cmo_sha256=control['cmo_sha256'],existing_auditor_source_import_crc=imports['Source_actual_promise_protocol'],new_source_self_crc=v1['self_crc'],existing_auditor_compatible=False,exact_auditor_source_can_be_recompiled_but_not_old_object_reused=True,fresh_admission_and_server_nonce_paths_still_required=True,no_crc_bypass_or_interface_substitution=True,no_new_control_compile_or_proof_grant=True,current14_boundary_sha256=new['failed_boundary_readback_sha256'],source_compile_limits=dict(prelaunch6291456KiB=True,group1048576KiB=True,live2097152KiB=True,live20percent=True,deadline30s=True))
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(dict(status=result['status'],output=str(out),sha256=sha(out)),indent=2))
