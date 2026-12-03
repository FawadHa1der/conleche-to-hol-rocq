"""Read-only repaired-source/three-control proposal review. Never compiles, loads HOL,
writes a FIFO, signals a process, or mutates a retained parent. Live readback optional.
"""
from pathlib import Path
import argparse,ast,hashlib,importlib.util,json,re,subprocess,sys,tempfile,difflib
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def load(n,h):
 p=L/n;assert sha(p)==h,(n,sha(p));return p,json.loads(p.read_text())
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);ap.add_argument('--live-readback',action='store_true');opts=ap.parse_args();out=Path(opts.output);assert not out.exists()
P,b=load('hol-native-promise-protocol-controls-build-proposal-v3.json','968ac7cf54a7a99dbd39dc052a634c5245d180384476097092ee73eec78784d5')
Q,plan=load('hol-native-promise-protocol-control-plan-v2.json','c7986124d2a57d161d50c0442fe3e28964556d34fec10bc0f1845ece4390fe2b')
OP,old=load('hol-native-promise-protocol-controls-build-proposal-v2.json','ee503cc4e8f4558d4935bab6bc2833d0418eb24105a9261578bc8673d08a47f3')
OQ,op=load('hol-native-promise-protocol-control-plan-v1.json','3136948524d02575581d0262c9d20820be6430be5be42e3b1e63d61d4338c589')
M,m=load('hol-native-promise-protocol-control-artifact-map-v2.json','b027e4d6ef73032597cb20f0d23ac9b26aa2040d64944a98a7551f2f220fcc6c')
CP,c=load('hol-native-promise-protocol-build-attempt5-checkpoint.json','bfabb74fceea6f350db53a5f5b061a92a67d57f69eb62151b397a751eb50616a')
SP,sbuild=load('hol-native-promise-protocol-build-proposal-v4.json','22a02e254ace124de52c0b51c85f4a707e82504f43227991a12c1682ed6f907d')
RP,repair=load('hol-native-promise-protocol-typeapp-repair-plan-v1.json','72c58f323ad3c60399a2de4280f39b0d2179fbf074eacee7365141d908645759')
BC,bc=load('hol-native-promise-protocol-build-attempt5-current14-boundary.json','d67d7ee0dd345dd9e241f13c95e81e2138e87bf59a5dc71c371a968956d2e2d7')
FP,fp=load('hol-native-promise-protocol-typeapp-proof-plan-v2.json','dee2a34a51fcceaa5bd905141594cd249dfbe50382f909b7af6821b318fdf1c1')
assert c['status']=='native_promise_protocol_source_built_not_executed'and c['kernel_or_session_not_executed']
assert c['native_live_retained']==13 and c['linux_terminal_historical']==48 and c['linux_liveness_or_restoration_claim']is False
assert len(c['commands'])==len(c['new_source_outputs'])==1
cmd=c['commands'][0]
assert cmd['passed']and cmd['exit_code']==0 and not cmd['remaining_group']and not cmd['cleanup']and cmd['guard_stop']is None and cmd['exception']is None
assert cmd['command']==sbuild['new_sources'][0]['command']and sha(cmd['log'])==cmd['log_sha256']
assert bc['helper_exit_code']==0 and bc['helper_reaped']and bc['after_current14_verifier_exit']==0
assert not bc['source_or_proof_guards_changed']and not bc['proof_or_fifo_request_executed']
assert sha(bc['raw_checkpoint'])==bc['raw_checkpoint_sha256']==sha(CP)
assert sha(bc['before_current14_report'])==bc['before_current14_report_sha256']==sha(bc['after_current14_report'])==bc['after_current14_report_sha256']=='e72ad505a5f71b8b09489b152ea92022a03c05d18eb852b864912ff37ef7f8fd'
assert json.loads(Path(bc['after_current14_report']).read_text())['native_count']==14
assert sha(bc['stdoutstderr'])==bc['stdoutstderr_sha256']
v=c['new_source_outputs'][0]
assert v['unit']=='Source_actual_promise_protocol'and v['self_crc']=='1cb7087e311210fd9cf8ec4c43bc6006'
for k in ['source','cmo','cmi']:assert sha(v[k])==v[k+'_sha256']
for p,h in c['artifacts'].items():assert sha(p)==h
assert Path(v['compiled_source']).read_bytes()==Path(v['source']).read_bytes()
assert sha(v['source'])==repair['new_source_sha256']=='19c8290c9f45fd90961132985129b642f94ed18c1b16d74274bf9d73f59238c7'
assert sha(repair['original_source'])==repair['original_source_sha256']and sha(repair['parser_source'])==repair['parser_source_sha256']
a=Path(repair['original_source']).read_text();z=Path(v['source']).read_text()
assert a.count(repair['exact_old_fragment'])==1 and a.replace(repair['exact_old_fragment'],repair['exact_new_fragment'])==z
assert a==repair['original_source_text']and z==repair['new_source_text']
statements=re.findall(r'(?m)^let (SOURCE_\w+) = prove\s*\(\s*`([^`]*)`',z)
assert statements==re.findall(r'(?m)^let (SOURCE_\w+) = prove\s*\(\s*`([^`]*)`',a)and len(statements)==21
assert z[z.index('let SOURCE_'):]==a[a.index('let SOURCE_'):]
assert not re.search(r'\b(?:new_axiom|mk_thm|CHEAT_TAC|Obj\.magic)\b',z)
assert re.findall(r'^open (\w+);;',z,re.M)==['Con_leche','Source_table_records']
for pathkey,hashkey in [('failed_proof_receipt','failed_proof_receipt_sha256'),('failed_proof_archive','failed_proof_archive_sha256'),('failed_boundary_verifier','failed_boundary_verifier_sha256'),('failed_boundary_review','failed_boundary_review_sha256'),('prior_numconv_repair_plan','prior_numconv_repair_plan_sha256')]:assert sha(repair[pathkey])==repair[hashkey]
nr=json.loads(Path(repair['prior_numconv_repair_plan']).read_text())
for provider in nr['direct_initialized_providers']:
 for pk,hk in [('accepted_proposal','proposal_sha256'),('accepted_receipt','receipt_sha256'),('root_review','root_review_sha256')]:assert sha(provider[pk])==provider[hk]
 for p,h in provider['triples'].items():assert sha(p)==h
assert 'checker5-warm-attempt3' in next(x for x in nr['direct_initialized_providers']if x['unit']=='Con_leche')['accepted_receipt']
for p,h in b['pinned_files'].items():assert sha(p)==h,('changed input',p)
for prior in [old,sbuild]:
 for p,h in prior['pinned_files'].items():assert b['pinned_files'][p]==h
assert b['limits']==old['limits']==dict(seconds_per_command=30,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=3145728)
for k in ['compile_environment','preprocessor','ocamlobjinfo','object_reader','parent_identity','forbidden_required_initialized_globals']:assert b[k]==old[k],k
assert b['parent_identity']==plan['old_parent_identity']==op['old_parent_identity']and b['parent_identity']['pid']==3731
for k in ['old_checkpoint','old_checkpoint_sha256','root_endpoint_review','root_endpoint_review_sha256','root_save_commit','old_session_directory','old_baseline_units','expected_exports','expected_fresh_log_markers','future_uninitialized_globals','historical_verified_markers']:assert plan[k]==op[k],k
assert plan['old_baseline_units']==429 and plan['new_baseline_units']==433 and plan['closed_exports']==21
assert plan['native_live_retained']==14 and plan['linux_terminal_historical']==48 and plan['no_proof_or_compile_grant']
assert plan['fresh_source_outputs']==[v]and plan['fresh_source_build_receipt']==str(CP)and plan['fresh_source_build_receipt_sha256']==sha(CP)
assert b['control_plan']==str(Q)and b['control_plan_sha256']==sha(Q)and b['actual_fresh_source_build']==str(CP)and b['actual_fresh_source_build_sha256']==sha(CP)
expected=dict(old['expected_interface_crcs']);expected[v['unit']]=v['self_crc'];assert b['expected_interface_crcs']==expected
assert len(plan['nonce'])==48 and plan['nonce']!=op['nonce']and re.fullmatch('[0-9a-f]{48}',plan['nonce'])
assert len(b['new_sources'])==len(plan['control_sources'])==3
for item,prior,control in zip(b['new_sources'],old['new_sources'],plan['control_sources']):
 for k in ['unit','compiled_name','uses_reviewed_original_camlp5','available_globals']:assert item[k]==prior[k],k
 assert item['source']==control['path']and sha(item['source'])==item['source_sha256']==control['sha256']
 assert control['template']==prior['source']and sha(control['template'])==control['template_sha256']==prior['source_sha256']
 t=Path(prior['source']).read_text().replace(op['nonce'],plan['nonce']).replace(op['request_directory'],plan['request_directory']).replace(op['new_session_directory'],plan['new_session_directory'])
 assert t==control['text']==Path(item['source']).read_text()
 assert not re.search(r'\b(?:new_axiom|mk_thm|CHEAT_TAC|Obj\.magic|prove)\b',t)
 commands=[arg.replace(old['build_directory'],b['build_directory']).replace(str(R/'.proof-native/hol-restoration-v1/promise-protocol-build-v2'),str(Path(v['cmo']).parent))for arg in prior['command']]
 assert item['command']==commands and '-pp'not in commands and '-cmi-file'not in commands
 assert not set(item['available_globals'])&set(b['forbidden_required_initialized_globals'])
assert Path(plan['control_sources'][1]['path']).read_bytes()==Path(op['control_sources'][1]['path']).read_bytes()
assert 'hyp th <> [] || frees (concl th) <> []'in plan['control_sources'][1]['text']
assert 'List.length actual <> 3'in plan['control_sources'][1]['text']
bs=Path(old['builder']).read_text().replace(OP.name,P.name).replace('authenticates exact13 native identities','authenticates exact14 native identities').replace("preservation_readback['native_count']==13 and preservation_readback['linux_terminal_count']==48","preservation_readback['native_count']==14 and preservation_readback['linux_terminal_historical_count']==48").replace("preservation_readback['linux_live_count_claimed']==0","preservation_readback['linux_live_claim'] is False").replace('native_live_retained=13,','native_live_retained=14,')
assert Path(b['builder']).read_text()==bs and sha(b['builder'])==b['builder_sha256']=='2a1d8bf336e6db0ee82d0b1ad48db923847f71e5cfc14d2c879be03357e6e362';ast.parse(bs)
diff=''.join(difflib.unified_diff(Path(old['builder']).read_text().splitlines(True),bs.splitlines(True),fromfile=old['builder'],tofile=b['builder']))
assert Path(b['derivation']['exact_builder_diff']['path']).read_text()==diff
assert m['proposal']==str(P)and m['proposal_sha256']==sha(P)and m['checkpoint_sha256']==sha(CP)
pat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M);comparisons=0
for row in m['actual_objects']:
 assert sha(row['path'])==row['sha256']and sha(row['objinfo_path'])==row['objinfo_sha256']
 t=subprocess.check_output([b['ocamlobjinfo'],row['path']],text=True,timeout=15);assert t==row['objinfo_text']==Path(row['objinfo_path']).read_text()
 im={n:h for h,n in pat.findall(t)};assert im==row['imports']and im[v['unit']]==v['self_crc']
 for n,h in im.items():assert expected[n]==h;comparisons+=1
assert comparisons==m['actual_cmo_cmi_crc_comparisons']
spec=importlib.util.spec_from_file_location('object_reader',b['object_reader']);reader=importlib.util.module_from_spec(spec);spec.loader.exec_module(reader)
raw=Path(v['cmo']).read_bytes();desc=reader.unit(reader.Decoder(raw[int.from_bytes(raw[12:16],'big'):]).decode());assert desc==v['descriptor']==m['actual_descriptor']
needed=sorted(set(desc['required_initializers']+desc['relocation_get_compunits']));assert needed==m['required_initialized_globals']==['Hol_fast','Stdlib','Stdlib__List','Stdlib__Printf']
assert set(needed)<=set(sbuild['new_sources'][0]['available_globals'])and not set(needed)&set(b['forbidden_required_initialized_globals'])
command=b['new_sources'][0]['command'];dirs=[Path(command[i+1])for i,arg in enumerate(command)if arg=='-I'];selected_count=0
assert [x['unit']for x in m['selected_first_found_interfaces']]==['Hol_fast','Con_leche','Source_table_records','Native_core_audit','Native_foundation_export_audit','Source_actual_promise_protocol','Unix','Dynlink']
for row in m['selected_first_found_interfaces']:
 unit=row['unit'];p=next(d/(unit.lower()+'.cmi')for d in dirs if(d/(unit.lower()+'.cmi')).exists());assert str(p)==row['path']and sha(p)==row['sha256']==b['pinned_files'][str(p)]
 t=subprocess.check_output([b['ocamlobjinfo'],str(p)],text=True,timeout=15);im={n:h for h,n in pat.findall(t)}
 assert t==row['objinfo_text']and im==row['imports']and im[unit]==row['expected_self_crc']==expected[unit]
 for n,h in im.items():assert expected[n]==h;selected_count+=1
pr=b['active_preservation'];assert sha(pr['reviewer'])==pr['reviewer_sha256']=='de156e431f833804f27ad72dedb7ee3b27328de6588458ca8c68e91f4917a225'
assert sha(pr['expected_report'])==pr['expected_report_sha256']=='e72ad505a5f71b8b09489b152ea92022a03c05d18eb852b864912ff37ef7f8fd'
assert sha(pr['identity_manifest'])==pr['identity_manifest_sha256']==plan['retained_parent_manifest_sha256']=='327df85c3bfae9b1234dc1bbf922b5b18835b1c965a42cffe922b2eeb395b63f'
assert pr['native_live_count']==14 and pr['linux_terminal_historical_count']==48 and pr['selected_baseline_units']==429
prtext=Path(pr['reviewer']).read_text();assert "3840860da889266e7c12d345cd9ad7fc424e580d7fdde3fbe262d85e44082431"in prtext
assert pr['failed_boundary']['sha256']==repair['failed_boundary_review_sha256']=='67a0ceb3fa72443d9815db1662e0582e6a80b555b5c165a0a005386066b56dfb'
parents=None
if opts.live_readback:
 td=Path(tempfile.mkdtemp(prefix='conleche-promise-typeapp-controls-review-'));po=td/'current14.json'
 r=subprocess.run([sys.executable,pr['reviewer'],'--output',str(po)],capture_output=True,text=True,timeout=360)
 assert r.returncode==0,(r.stdout,r.stderr);assert sha(po)==pr['expected_report_sha256'];parents=json.loads(po.read_text())
 assert parents['native_count']==14 and parents['linux_terminal_historical_count']==48 and parents['linux_live_claim']is False
 assert any(x['identity']==b['parent_identity']and x['baseline_units']==429 for x in parents['native_parents'])
assert fp['limits']==dict(seconds=180,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
assert fp['expected_closed_exports']==21 and fp['expected_source_axioms']==3 and fp['prospective_baseline_units']==433
assert fp['control_build_proposal']==dict(path=str(P),sha256=sha(P))and fp['source_artifact_map']==dict(path=str(M),sha256=sha(M))
assert fp['no_controls_or_initializer_or_fifo_launched']and 'pending_actual_control_artifacts'in fp['status']
# The reviewed compile has now returned. Validate exact actual outputs, not a build claim.
AC,ac=load('hol-native-promise-protocol-controls-v3-build-attempt1-checkpoint.json','a8d60f050d3ce39baa8920df30c26e548837d88db7e05724c7631e3e1d05676e')
AW,aw=load('hol-native-promise-protocol-controls-v3-build-attempt1-wrapper.json','35e6cc1221d8438e5a887ddd965b18c24c243f6f20ff31562eafacaa16fe84a6')
assert aw['helper_exit_code']==0 and aw['helper_reaped']and aw['raw_checkpoint_sha256']==aw['durable_checkpoint_sha256']==sha(AC)
assert sha(aw['raw_checkpoint'])==sha(AC)and sha(aw['stdoutstderr'])==aw['stdoutstderr_sha256']
assert ac['status']=='native_promise_protocol_controls_built_not_executed'and ac['proposal_sha256']==sha(P)and ac['kernel_or_session_not_executed']
assert ac['native_live_retained']==14 and ac['linux_terminal_historical']==48 and ac['linux_liveness_or_restoration_claim']is False
assert sha(ac['preservation_readback'])==ac['preservation_readback_sha256']=='e72ad505a5f71b8b09489b152ea92022a03c05d18eb852b864912ff37ef7f8fd'
for path,h in ac['artifacts'].items():assert sha(path)==h
assert len(ac['commands'])==len(ac['new_source_outputs'])==3
actual_controls=[];control_crcs=0
for command,item,output in zip(ac['commands'],b['new_sources'],ac['new_source_outputs']):
 assert command['command']==item['command']and command['passed']and command['exit_code']==0
 assert command['remaining_group']==command['cleanup']==[]and command['guard_stop']is None and command['exception']is None
 assert command['group_rss_cap_kib']==1048576 and command['prelaunch_free_floor_kib']==3145728 and command['deadline_seconds']==30
 assert command['seconds']<30 and command['peak_group_rss_kib']<=1048576 and command['minimum_free_kib']>=2097152 and command['minimum_free_percent']>=20
 assert sha(command['log'])==command['log_sha256']
 assert output['unit']==item['unit']and output['source']==item['source']and output['source_sha256']==item['source_sha256']
 for k in ['source','cmo','cmi']:assert sha(output[k])==output[k+'_sha256']
 assert sha(output['compiled_source'])==output['source_sha256']
 raw=Path(output['cmo']).read_bytes();descriptor=reader.unit(reader.Decoder(raw[int.from_bytes(raw[12:16],'big'):]).decode());assert descriptor==output['descriptor']
 required=sorted(set(descriptor['required_initializers']+descriptor['relocation_get_compunits']))
 assert set(required)<=set(item['available_globals'])and not set(required)&set(b['forbidden_required_initialized_globals'])
 assert output['unit']not in expected;expected[output['unit']]=output['self_crc']
 for kind in ['cmo','cmi']:
  path=Path(output[kind]);t=subprocess.check_output([b['ocamlobjinfo'],str(path)],text=True,timeout=15)
  assert t==Path(str(path)+'.objinfo.txt').read_text()
  im={n:h for h,n in pat.findall(t)};assert im[output['unit']]==output['self_crc']
  if kind=='cmo':assert im==output['imports']
  assert not set(im)&set(b['forbidden_required_initialized_globals'])
  for name,h in im.items():assert expected[name]==h;control_crcs+=1
 actual_controls.append(dict(unit=output['unit'],cmo_sha256=output['cmo_sha256'],cmi_sha256=output['cmi_sha256'],self_crc=output['self_crc'],required_globals=required))
for p in [plan['request_directory'],plan['new_session_directory']]:assert not Path(p).exists(),p
result=dict(actual_control_receipt_sha256=sha(AC),actual_control_wrapper_sha256=sha(AW),actual_controls=actual_controls,control_cmo_cmi_crc_comparisons=control_crcs,all_three_compilers_and_helper_exited_reaped=True,status='repaired_promise_actual_source_and_three_compiled_controls_review_passed_no_proof',reviewer_sha256=sha(__file__),proposal_sha256=sha(P),plan_sha256=sha(Q),artifact_map_sha256=sha(M),proof_plan_sha256=sha(FP),actual_source_receipt_sha256=sha(CP),actual_source_current14_sidecar_sha256=sha(BC),source_crc=v['self_crc'],all21_statements_and_proof_bodies_unchanged=True,pinned_files=len(b['pinned_files']),source_cmo_cmi_crc_comparisons=comparisons,selected_first_found_interface_crc_comparisons=selected_count,actual_required_globals=needed,source_direct_quotation_providers_authenticated=True,three_control_templates_only_fresh_nonce_and_paths=True,export_auditor_byte_identical=True,builder_monitor_and_cleanup_unchanged=True,control_limits=b['limits'],future_proof_limits=fp['limits'],current14_live_readback=parents,live_readback_skipped=not opts.live_readback,selected3731_failed_suffix_preserved=True,linux48_terminal_historical_not_live=True,all_previous_attempts_preserved=True,no_compiler_link_proof_fifo_signal_or_parent_mutation=True)
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(dict(status=result['status'],output=str(out),sha256=sha(out)),indent=2))
