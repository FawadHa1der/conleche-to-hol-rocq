"""Read-only actual source7 artifacts/ABI and old exact-auditor compatibility check.
No source/control compilation, HOL initialization, FIFO access or process action.
"""
from pathlib import Path
import argparse,hashlib,importlib.util,json,re,subprocess
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def load(p):return json.loads(Path(p).read_text())
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);args=ap.parse_args();out=Path(args.output);assert not out.exists()
oldp=L/'hol-native-promise-protocol-build-attempt6-checkpoint.json';newp=L/'hol-native-promise-protocol-build-attempt7-checkpoint.json';wp=L/'hol-native-promise-protocol-build-attempt7-wrapper.json'
assert sha(oldp)=='f46ca4f3b896709e48f52d2bdb0a3a08cbae120ddbfec509fce65f3ca81dad63'and sha(newp)=='7505da8e5d646078d733f262a450543b226a8da7e854be07d2610bf78cd9611a'and sha(wp)=='53ce8a2bbc0a0bae33a523102f9cb1c39a30527105d79fb19fa9e1af0e340c56'
old=load(oldp);new=load(newp);w=load(wp)
assert w['helper_exit_code']==0 and w['helper_reaped']and w['raw_checkpoint_sha256']==w['durable_checkpoint_sha256']==sha(newp)
assert sha(w['raw_checkpoint'])==sha(newp)and sha(w['stdoutstderr'])==w['stdoutstderr_sha256']
assert new['status']=='native_promise_protocol_source_built_not_executed'and new['kernel_or_session_not_executed']and new['native_live_retained']==14
assert len(new['commands'])==len(new['new_source_outputs'])==1
cmd=new['commands'][0];assert cmd['passed']and cmd['exit_code']==0 and cmd['remaining_group']==cmd['cleanup']==[]and cmd['guard_stop']is None and cmd['exception']is None
assert cmd['prelaunch_free_floor_kib']==6291456 and cmd['group_rss_cap_kib']==1048576 and cmd['deadline_seconds']==30 and cmd['minimum_free_kib']>=2097152 and cmd['minimum_free_percent']>=20
assert new['failed_boundary_readback_sha256']=='1d43233e220a14f1785d5a9e900a670542bccdd7caa5954cb346caf03586f9e1'and sha(new['failed_boundary_readback'])==new['failed_boundary_readback_sha256']
for receipt in [old,new]:
 for f,h in receipt['artifacts'].items():assert sha(f)==h
v0=old['new_source_outputs'][0];v1=new['new_source_outputs'][0]
for v in [v0,v1]:
 for k in ['source','cmo','cmi']:assert sha(v[k])==v[k+'_sha256']
 assert Path(v['compiled_source']).read_bytes()==Path(v['source']).read_bytes()
assert v0['unit']==v1['unit']=='Source_actual_promise_protocol'
planp=L/'hol-native-promise-protocol-stage-labels-plan-v1.json';assert sha(planp)=='5f4ca1d5fae666d9fc64ed9979c4088af5948c10b592904ccb1fbf148ee7a148';plan=load(planp)
text=Path(v1['source']).read_text()
for ins in plan['insertions']:text=text.replace(ins['inserted_text'],'',1)
assert text==Path(v0['source']).read_text()and len(plan['insertions'])==21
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
cp=L/'hol-native-promise-protocol-controls-v4-build-attempt1-checkpoint.json';assert sha(cp)=='282c68a9b99eb4d3b9a58ee0fdf55c31333c41651f896a40919028872162c597';control=next(x for x in load(cp)['new_source_outputs']if x['unit']=='Native_promise_protocol_export_audit')
for k in ['source','cmo','cmi']:assert sha(control[k])==control[k+'_sha256']
info=subprocess.check_output([base['ocamlobjinfo'],control['cmo']],text=True,timeout=15);imports={n:h for h,n in pat.findall(info)}
assert imports==control['imports']and imports['Source_actual_promise_protocol']==v0['self_crc']and imports['Source_actual_promise_protocol']!=v1['self_crc']
assert control['cmo_sha256']=='e47a7db5f172ab05e8821cc5d7b6fd597529f585f19a5f48d4300574c0641c59'
result=dict(status='actual_stage_labelled_source_compiled_auditor_reuse_incompatible',reviewer_sha256=sha(__file__),source_build_receipt_sha256=sha(newp),wrapper_sha256=sha(wp),all_compiler_helper_exits_reaped=True,remaining_compiler_group=[],no_initializer_or_new_theorem=True,actual_source_artifacts=actual,external_import_crc_comparisons=comparisons,only_source_self_crc_changed_in_import_map=changed,all21_statements_and_tactic_bodies_byte_unchanged=True,anonymous_prints_only=True,existing_auditor_cmo_sha256=control['cmo_sha256'],existing_auditor_source_import_crc=imports['Source_actual_promise_protocol'],new_source_self_crc=v1['self_crc'],existing_auditor_compatible=False,exact_auditor_source_can_be_recompiled_but_not_old_object_reused=True,fresh_admission_and_server_nonce_paths_still_required=True,no_crc_bypass_or_interface_substitution=True,no_new_control_compile_or_proof_grant=True,current14_boundary_sha256=new['failed_boundary_readback_sha256'],source_compile_limits=dict(prelaunch6291456KiB=True,group1048576KiB=True,live2097152KiB=True,live20percent=True,deadline30s=True))
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(dict(status=result['status'],output=str(out),sha256=sha(out)),indent=2))
