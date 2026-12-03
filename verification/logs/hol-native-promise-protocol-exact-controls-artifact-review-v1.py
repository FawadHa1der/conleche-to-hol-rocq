"""Read-only actual source and exact-conclusion control review; no proof/compiler/FIFO."""
from pathlib import Path
import argparse,ast,difflib,hashlib,json,re,subprocess,sys,tempfile,importlib.util
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for x in iter(lambda:f.read(1048576),b''):h.update(x)
 return h.hexdigest()
def load(p):return json.loads(Path(p).read_text())
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);ap.add_argument('--live-readback',action='store_true');a=ap.parse_args();out=Path(a.output);assert not out.exists()
P=L/'hol-native-promise-protocol-controls-build-proposal-v4.json';assert sha(P)=='dfcce5af71d28d0a2d16ed70bb3d5f73dbe9a8ccb470094b9555af984d2cc290';q=load(P)
BP=Path(q['base_proposal']['path']);assert sha(BP)==q['base_proposal']['sha256']=='968ac7cf54a7a99dbd39dc052a634c5245d180384476097092ee73eec78784d5';b=load(BP)
QP=Path(q['control_plan']['path']);assert sha(QP)==q['control_plan']['sha256']=='d0315f6a35dfffa0cc747be34506d202110a60b82b17d2dba3d0d4fa62c2d055';plan=load(QP)
op=load(b['control_plan']);assert plan['base_control_plan']['path']==b['control_plan']and plan['base_control_plan']['sha256']==b['control_plan_sha256']
assert q['limits']==b['limits']==dict(seconds_per_command=30,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=3145728)
pins=dict(b['pinned_files'])
for p,h in q['additional_pins'].items():
 if p in pins:assert pins[p]==h
 pins[p]=h
for p,h in pins.items():assert sha(p)==h,('changed pin',p)
C=Path(q['actual_source_receipt']['path']);assert sha(C)==q['actual_source_receipt']['sha256']=='f46ca4f3b896709e48f52d2bdb0a3a08cbae120ddbfec509fce65f3ca81dad63';c=load(C)
W=L/'hol-native-promise-protocol-build-attempt6-wrapper.json';assert sha(W)=='7d3381becca93bf804309744cf27332d4fecb7fd1da8ab44a338e32b42ec8647';w=load(W)
assert w['helper_exit_code']==0 and w['helper_reaped']and w['raw_checkpoint_sha256']==w['durable_checkpoint_sha256']==sha(C)and sha(w['raw_checkpoint'])==sha(C)
assert sha(w['stdoutstderr'])==w['stdoutstderr_sha256']
assert c['status']=='native_promise_protocol_source_built_not_executed'and c['kernel_or_session_not_executed']and c['native_live_retained']==14
assert c['failed_boundary_readback_sha256']=='44e1072d47ccb5abe1c43b882fe39b8fdb76b6db2d9e4730b53e6dd344040236'and sha(c['failed_boundary_readback'])==c['failed_boundary_readback_sha256']
assert len(c['commands'])==len(c['new_source_outputs'])==1;x=c['commands'][0]
assert x['passed']and x['exit_code']==0 and x['remaining_group']==x['cleanup']==[]and x['guard_stop']is None and x['exception']is None
assert x['prelaunch_free_floor_kib']==6291456 and x['group_rss_cap_kib']==1048576 and x['deadline_seconds']==30
assert sha(x['log'])==x['log_sha256']and x['minimum_free_kib']>=2097152 and x['minimum_free_percent']>=20
v=c['new_source_outputs'][0]
assert v['unit']=='Source_actual_promise_protocol'and v['self_crc']==q['source_self_crc']==plan['source_self_crc']=='2de061ab64831c335d8596fd10187a88'
for k in ['source','cmo','cmi']:assert sha(v[k])==v[k+'_sha256']
for p,h in c['artifacts'].items():assert sha(p)==h
assert Path(v['compiled_source']).read_bytes()==Path(v['source']).read_bytes()
source=Path(v['source']).read_text();assert sha(v['source'])=='4e2ae20c810dce5429757d54d87d05e82af440ce3220c4f3b7361286f918d11d'
repair=load(L/'hol-native-promise-protocol-token-spacing-repair-plan-v1.json');assert source==repair['new_source_text']
assert source==repair['original_source_text'].replace('=\\','= \\').replace('.~','. ~')
assert 'new_axiom'not in source and 'mk_thm'not in source and 'CHEAT_TAC'not in source
terms=re.findall(r'(?m)^let (SOURCE_\w+) = prove\s*\(\s*`([^`]*)`',source);assert len(terms)==21
expected=[('Source_actual_promise_protocol.'+name,t)for name,t in terms]
assert [name for name,t in expected]==plan['expected_export_names']==op['expected_exports']
assert plan['expected_conclusion_source']==dict(path=v['source'],sha256=v['source_sha256'])
assert len(plan['nonce'])==48 and re.fullmatch('[0-9a-f]{48}',plan['nonce'])and plan['nonce']!=op['nonce']
assert plan['selected_parent_identity']==b['parent_identity']and b['parent_identity']['pid']==3731 and plan['selected_baseline_units']==429 and plan['prospective_baseline_units']==433
assert len(q['controls'])==len(plan['control_sources'])==len(b['new_sources'])==3
source_expected='let native_promise_protocol_expected = [\n'+''.join('  ('+json.dumps(n)+', '+json.dumps(t)+');\n'for n,t in expected)+']\n'
extra='''  if names <> List.map fst native_promise_protocol_expected
  then failwith "NATIVE PROMISE PROTOCOL: unexpected export names/order";
  List.iter2 (fun (name,th) (expected_name,expected_text) ->
    if name <> expected_name || not (aconv (concl th) (parse_term expected_text))
    then failwith ("NATIVE PROMISE PROTOCOL: unexpected theorem conclusion " ^ name))
    exports native_promise_protocol_expected;
'''
for control,planned,item,oldcontrol in zip(q['controls'],plan['control_sources'],b['new_sources'],op['control_sources']):
 assert control==planned and control['unit']==item['unit']and control['template']==dict(path=item['source'],sha256=item['source_sha256'])
 assert sha(control['source']['path'])==control['source']['sha256']and sha(control['template']['path'])==control['template']['sha256']
 prior=Path(control['template']['path']).read_text();text=prior.replace(op['nonce'],plan['nonce']).replace(op['request_directory'],plan['request_directory']).replace(op['new_session_directory'],plan['new_session_directory'])
 if control['kind']=='export-audit':
  assert '`'not in prior and 'parse_term'not in prior
  text=text.replace('let () =\n',source_expected+'let () =\n').replace('  List.iter (fun (name,th) ->\n',extra+'  List.iter (fun (name,th) ->\n')
  assert 'hyp th <> [] || frees (concl th) <> []'in text and 'List.length actual <> 3'in text
  assert 'Native_core_audit.native_core_expected_axioms'in text
  for _,t in expected:assert '.~'not in t and '=\\'not in t
 assert text==Path(control['source']['path']).read_text()
 assert not re.search(r'\b(?:new_axiom|mk_thm|CHEAT_TAC|Obj\.magic|prove)\b',text)
 assert not any(ord(ch)>127 for ch in text)
assert sha(q['builder'])==q['builder_sha256']=='3ac24e06d75216acf94f402eeddd5d4a335c9c7e181c5450eb7d3cf56cc6d4fd'
s=Path(q['builder']).read_text();old=Path(b['builder']).read_text();ast.parse(s)
assert sha(q['builder_delta']['path'])==q['builder_delta']['sha256']=='09723c45df8045cdaf84f43de0b0a88827ae7d073804357e80f7e84c3674ac69'
assert Path(q['builder_delta']['path']).read_text()==''.join(difflib.unified_diff(old.splitlines(True),s.splitlines(True),fromfile=b['builder'],tofile=q['builder']))
assert s[s.index('def host():'):]==old[old.index('def host():'):]
assert s[s.index('# Explicit revised preservation gate'):s.index('def host():')]==old[old.index('# Explicit revised preservation gate'):old.index('def host():')].replace("preservation_readback['linux_terminal_historical_count']==48","preservation_readback['linux_terminal_count']==48").replace("preservation_readback['linux_live_claim'] is False","preservation_readback['linux_live_count_claimed']==0")
assert "assert d['limits']==q['limits']and len(d['new_sources'])==len(q['controls'])==3"in s
assert "if path in d['pinned_files']:assert d['pinned_files'][path]==h"in s
oldsource=load(b['actual_fresh_source_build'])['new_source_outputs'][0];expectedcrc=dict(b['expected_interface_crcs']);expectedcrc[v['unit']]=v['self_crc']
pat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M);source_comparisons=0
for kind in ['cmo','cmi']:
 path=Path(v[kind]);text=subprocess.check_output([b['ocamlobjinfo'],str(path)],text=True,timeout=15);assert text==Path(str(path)+'.objinfo.txt').read_text();imports={n:h for h,n in pat.findall(text)}
 assert imports[v['unit']]==v['self_crc']
 if kind=='cmo':assert imports==v['imports']
 for n,h in imports.items():assert expectedcrc[n]==h;source_comparisons+=1
spec=importlib.util.spec_from_file_location('reader',b['object_reader']);reader=importlib.util.module_from_spec(spec);spec.loader.exec_module(reader)
raw=Path(v['cmo']).read_bytes();desc=reader.unit(reader.Decoder(raw[int.from_bytes(raw[12:16],'big'):]).decode());assert desc==v['descriptor']
needed=sorted(set(desc['required_initializers']+desc['relocation_get_compunits']));assert needed==['Hol_fast','Stdlib','Stdlib__List','Stdlib__Printf']
assert not set(needed)&set(b['forbidden_required_initialized_globals'])
commands=[]
for item,control in zip(b['new_sources'],q['controls']):
 cmd=[arg.replace(b['build_directory'],q['build_directory']).replace(str(Path(oldsource['cmo']).parent),str(Path(v['cmo']).parent))for arg in item['command']]
 assert '-pp'not in cmd and '-cmi-file'not in cmd and cmd.count('-c')==cmd.count('-o')==1
 assert item['available_globals']==b['new_sources'][0]['available_globals']and set(needed)<=set(item['available_globals'])
 commands.append(cmd)
dirs=[Path(commands[0][i+1])for i,z in enumerate(commands[0])if z=='-I'];selected=[];interface_comparisons=0
for unit in ['Hol_fast','Con_leche','Source_table_records','Native_core_audit','Native_foundation_export_audit','Source_actual_promise_protocol','Unix','Dynlink']:
 path=next(d/(unit.lower()+'.cmi')for d in dirs if(d/(unit.lower()+'.cmi')).exists());assert sha(path)==pins[str(path)]
 text=subprocess.check_output([b['ocamlobjinfo'],str(path)],text=True,timeout=15);imports={n:h for h,n in pat.findall(text)}
 assert imports[unit]==expectedcrc[unit]
 for n,h in imports.items():assert expectedcrc[n]==h;interface_comparisons+=1
 selected.append(dict(unit=unit,path=str(path),sha256=sha(path),self_crc=imports[unit],import_count=len(imports)))
pr=q['active_preservation'];assert sha(pr['reviewer'])==pr['reviewer_sha256']=='5335f95ceed3dfc5c8a8f6cd539e2f3e8d74c7bcbeb99001ec16b8f734e940c9'
assert sha(pr['expected_report'])==pr['expected_report_sha256']=='44e1072d47ccb5abe1c43b882fe39b8fdb76b6db2d9e4730b53e6dd344040236'
assert pr['selected_baseline_units']==429 and pr['native_live_count']==14 and pr['linux_terminal_historical_count']==48
parents=None
if a.live_readback:
 D=Path(tempfile.mkdtemp(prefix='conleche-promise-exact-controls-review-'));dest=D/'current14.json';run=subprocess.run([sys.executable,pr['reviewer'],'--output',str(dest)],capture_output=True,text=True,timeout=120)
 assert run.returncode==0,(run.stdout,run.stderr);assert sha(dest)==pr['expected_report_sha256'];parents=load(dest)
 assert parents['native_count']==14 and len(parents['complete_failed_request_chain'])==2
AC=L/'hol-native-promise-protocol-controls-v4-build-attempt1-checkpoint.json';assert sha(AC)=='282c68a9b99eb4d3b9a58ee0fdf55c31333c41651f896a40919028872162c597';ac=load(AC)
AW=L/'hol-native-promise-protocol-controls-v4-build-attempt1-wrapper.json';assert sha(AW)=='bfff84f5792555743777394f2782f053f9f3468b429625a4b75cfacc524a90a8';aw=load(AW)
assert aw['helper_exit_code']==0 and aw['helper_reaped']and aw['raw_checkpoint_sha256']==aw['durable_checkpoint_sha256']==sha(AC)and sha(aw['raw_checkpoint'])==sha(AC)
assert sha(aw['stdoutstderr'])==aw['stdoutstderr_sha256']
assert ac['status']=='native_promise_protocol_controls_built_not_executed'and ac['kernel_or_session_not_executed']and ac['proposal_sha256']==sha(P)
assert ac['native_live_retained']==14 and ac['linux_terminal_historical']==48 and not ac['linux_liveness_or_restoration_claim']
assert sha(ac['preservation_readback'])==ac['preservation_readback_sha256']=='44e1072d47ccb5abe1c43b882fe39b8fdb76b6db2d9e4730b53e6dd344040236'
for path,h in ac['artifacts'].items():assert sha(path)==h
assert len(ac['commands'])==len(ac['new_source_outputs'])==3
controls_actual=[];control_comparisons=0
for command,expected_cmd,output,control,item in zip(ac['commands'],commands,ac['new_source_outputs'],q['controls'],b['new_sources']):
 assert command['command']==expected_cmd and command['passed']and command['exit_code']==0
 assert command['remaining_group']==command['cleanup']==[]and command['guard_stop']is None and command['exception']is None
 assert command['prelaunch_free_floor_kib']==3145728 and command['group_rss_cap_kib']==1048576 and command['deadline_seconds']==30
 assert command['minimum_free_kib']>=2097152 and command['minimum_free_percent']>=20 and command['peak_group_rss_kib']<=1048576 and command['seconds']<30
 assert sha(command['log'])==command['log_sha256']
 assert output['unit']==control['unit']and output['source']==control['source']['path']and output['source_sha256']==control['source']['sha256']
 for kind in ['source','cmo','cmi']:assert sha(output[kind])==output[kind+'_sha256']
 assert sha(output['compiled_source'])==output['source_sha256']
 raw=Path(output['cmo']).read_bytes();descriptor=reader.unit(reader.Decoder(raw[int.from_bytes(raw[12:16],'big'):]).decode());assert descriptor==output['descriptor']
 need=sorted(set(descriptor['required_initializers']+descriptor['relocation_get_compunits']))
 assert set(need)<=set(item['available_globals'])and not set(need)&set(b['forbidden_required_initialized_globals'])
 assert output['unit']not in expectedcrc;expectedcrc[output['unit']]=output['self_crc']
 for kind in ['cmo','cmi']:
  path=Path(output[kind]);text=subprocess.check_output([b['ocamlobjinfo'],str(path)],text=True,timeout=15);assert text==Path(str(path)+'.objinfo.txt').read_text()
  imports={n:h for h,n in pat.findall(text)};assert imports[output['unit']]==output['self_crc']
  if kind=='cmo':assert imports==output['imports']
  assert not set(imports)&set(b['forbidden_required_initialized_globals'])
  for name,h in imports.items():assert expectedcrc[name]==h;control_comparisons+=1
 controls_actual.append(dict(unit=output['unit'],cmo_sha256=output['cmo_sha256'],cmi_sha256=output['cmi_sha256'],self_crc=output['self_crc'],required_globals=need))
for path in [plan['request_directory'],plan['new_session_directory']]:assert not Path(path).exists()
result=dict(actual_control_receipt_sha256=sha(AC),actual_control_wrapper_sha256=sha(AW),actual_controls=controls_actual,control_crc_comparisons=control_comparisons,all_control_compiler_and_helper_exits_reaped=True,status='exact_conclusion_actual_three_controls_review_passed_no_proof',reviewer_sha256=sha(__file__),proposal_sha256=sha(P),control_plan_sha256=sha(QP),actual_source_receipt_sha256=sha(C),source_compile_helper_and_child_exits_reaped=True,actual_source_cmo_sha256=v['cmo_sha256'],actual_source_cmi_sha256=v['cmi_sha256'],source_self_crc=v['self_crc'],pins=len(pins),actual_source_crc_comparisons=source_comparisons,selected_interface_crc_comparisons=interface_comparisons,selected_first_found_interfaces=selected,actual_source_required_globals=needed,expected_conclusions=21,expected_strings_exactly_new_source=True,five_corrected_statement_quotations_not_reused_from_old_source=True,auditor_adds_only_order_and_aconv_checks=True,no_theorem_or_axiom_construction=True,admission_server_only_nonce_path_deltas=True,monitors_environment_abi_resource_and_reaping_unchanged=True,limits=q['limits'],prospective_baseline_units=433,current_native_boundary=parents,live_readback_skipped=not a.live_readback,no_compiler_proof_fifo_signal_or_parent_action=True,exact_compile_commands=commands)
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(dict(status=result['status'],output=str(out),sha256=sha(out)),indent=2))
