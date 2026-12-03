"""Read-only fresh residual-diagnostic controls proposal, actual source9 and CRC review.
No compilation, theorem initialization, FIFO access, signal or parent mutation.
"""
from pathlib import Path
import argparse,ast,difflib,hashlib,importlib.util,json,re,subprocess,sys,tempfile
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def load(p):return json.loads(Path(p).read_text())
def ref(v):assert sha(v['path'])==v['sha256'];return Path(v['path'])
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);ap.add_argument('--live-readback',action='store_true');args=ap.parse_args();out=Path(args.output);assert not out.exists()
P=L/'hol-native-promise-protocol-controls-build-proposal-v7.json';assert sha(P)=='47a74591464fa61dcb5b721a9ea8c1e0e836a949542fcb9de1593010311fda84';q=load(P)
B=ref(q['base_proposal']);assert sha(B)=='968ac7cf54a7a99dbd39dc052a634c5245d180384476097092ee73eec78784d5';b=load(B)
O=ref(q['previous_controls_proposal']);assert sha(O)=='cf43c82ade27319fb8ef54ee4393f91dbb0660f94f5d80ada48ed62c82deb13f';old=load(O)
planp=ref(q['control_plan']);assert sha(planp)=='192aab12ab9c148e07e0a9d435e00f30a8974d663b29c9f9559b8f118d9fe306';plan=load(planp)
assert ref(plan['base_control_plan'])==ref(old['control_plan']);op=load(plan['base_control_plan']['path'])
limits=dict(seconds_per_command=30,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=3145728)
assert q['limits']==old['limits']==b['limits']==limits and not q['control_guard_changes']and not q['semantic_theorem_acceptance_claimed']
pins=dict(b['pinned_files'])
for p,h in q['additional_pins'].items():
 if p in pins:assert pins[p]==h
 pins[p]=h
for p,h in old['additional_pins'].items():assert pins[p]==h
for p,h in pins.items():assert sha(p)==h,('changed pin',p)
assert sha(q['builder'])==q['builder_sha256']=='ea764c1a8d7da668c8a4c454bc4ff564e3f11a59f877ba9731f6630aca90e629'
assert ref(q['builder_template'])==Path(old['builder']);prior=Path(old['builder']).read_text();s=Path(q['builder']).read_text();ast.parse(s)
assert s==prior.replace(O.name,P.name)
assert ref(q['builder_delta']).read_text()==''.join(difflib.unified_diff(prior.splitlines(True),s.splitlines(True),fromfile=old['builder'],tofile=q['builder']))
source_receipt=ref(q['actual_source_receipt']);assert sha(source_receipt)=='9d298897d055385ff42022aba1d40f037a2cc622403aefde578531025032a09f';c=load(source_receipt);v=c['new_source_outputs'][0]
review=ref(q['actual_source_artifact_reviewer']);assert sha(review)=='5f32c940c33fd81595f98895682dd4071b640ee030ad6e8b1c3dc8f517f7ed0c'
T=Path(tempfile.mkdtemp(prefix='conleche-residual-controls-review-'));arpath=T/'source-artifacts.json';r=subprocess.run([sys.executable,str(review),'--output',str(arpath)],capture_output=True,text=True,timeout=120);assert r.returncode==0,(r.stdout,r.stderr)
assert sha(arpath)==q['actual_source_artifact_report']['sha256']=='e6873e9c1a979546ebf805fbe577b0267996bf836f569636ac765b8dec080863';ref(q['actual_source_artifact_report']);ar=load(arpath)
assert ar['all_compiler_helper_exits_reaped']and ar['existing_auditor_compatible']is False and ar['no_initializer_or_new_theorem']
assert v['unit']=='Source_actual_promise_protocol'and v['self_crc']==q['source_self_crc']==plan['source_self_crc']=='86eaf88775fd683c96ce3b17e795603a'
assert plan['source_build_receipt']==q['actual_source_receipt']
for key,kind in [('source','source'),('source_cmo','cmo'),('source_cmi','cmi')]:assert plan[key]==dict(path=v[kind],sha256=v[kind+'_sha256']);ref(plan[key])
assert len(plan['nonce'])==48 and re.fullmatch('[0-9a-f]{48}',plan['nonce'])and plan['nonce']!=op['nonce']
assert plan['request_directory']!=op['request_directory']and plan['new_session_directory']!=op['new_session_directory']
assert plan['selected_parent_identity']==b['parent_identity']and b['parent_identity']['pid']==3731 and plan['selected_baseline_units']==429 and plan['prospective_baseline_units']==433
assert q['controls']==plan['control_sources']and len(q['controls'])==len(b['new_sources'])==3
source=Path(v['source']).read_text();terms=re.findall(r'(?m)^let (SOURCE_\w+) = prove\s*\(\s*`([^`]*)`',source);assert len(terms)==21
expected=[('Source_actual_promise_protocol.'+name,t)for name,t in terms];assert [n for n,t in expected]==plan['expected_export_names']==op['expected_export_names']
assert plan['expected_conclusion_source']==plan['source'];expected_text='let native_promise_protocol_expected = [\n'+''.join('  ('+json.dumps(n)+', '+json.dumps(t)+');\n'for n,t in expected)+']\n'
diffs=[];commands=[];source_dir=str(Path(v['cmo']).parent);old_source_dir=str(Path(load(b['actual_fresh_source_build'])['new_source_outputs'][0]['cmo']).parent)
for nc,oc,item in zip(q['controls'],op['control_sources'],b['new_sources']):
 assert nc['unit']==oc['unit']==item['unit']and nc['kind']==oc['kind']and nc['template']==oc['source'];ref(nc['source']);ref(nc['template'])
 oldtext=Path(oc['source']['path']).read_text();text=Path(nc['source']['path']).read_text()
 if nc['kind']=='export-audit':
  assert nc['source']==oc['source']and text==oldtext and sha(nc['source']['path'])=='44f0cd6d02e92370246c5ee2ff8ae998b488cc8fc5047af515a9e198fffb1375'
  assert text.count(expected_text)==1 and 'aconv (concl th) (parse_term expected_text)'in text and 'hyp th <> [] || frees (concl th) <> []'in text and 'List.length actual <> 3'in text
  assert 'Native_core_audit.native_core_expected_axioms'in text
 else:
  expected_control=oldtext.replace(op['nonce'],plan['nonce']).replace(op['request_directory'],plan['request_directory']).replace(op['new_session_directory'],plan['new_session_directory'])
  assert text==expected_control and text!=oldtext
  diffs.append(''.join(difflib.unified_diff(oldtext.splitlines(True),text.splitlines(True),fromfile=oc['source']['path'],tofile=nc['source']['path'])))
 assert not re.search(r'\b(?:new_axiom|mk_thm|CHEAT_TAC|Obj\.magic|prove)\b',text)
 command=[arg.replace(b['build_directory'],q['build_directory']).replace(old_source_dir,source_dir)for arg in item['command']]
 assert command.count('-c')==command.count('-o')==1 and '-pp'not in command and '-cmi-file'not in command
 commands.append(command)
assert ref(q['control_source_delta']).read_text()==''.join(diffs)
assert plan['auditor_source_byte_identical_to_prior']and plan['auditor_object_reuse_forbidden_incompatible_crc']and plan['fresh_admission_server_paths_and_nonce']
# Actual first-found compiler providers include the newly emitted source interface.
expectedcrc=dict(b['expected_interface_crcs']);expectedcrc[v['unit']]=v['self_crc'];pat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M);selected=[];comparisons=0
for command in commands:
 dirs=[Path(command[i+1])for i,x in enumerate(command)if x=='-I']
 for unit in ['Hol_fast','Con_leche','Source_table_records','Native_core_audit','Native_foundation_export_audit','Source_actual_promise_protocol','Unix','Dynlink']:
  path=next(d/(unit.lower()+'.cmi')for d in dirs if(d/(unit.lower()+'.cmi')).exists());assert sha(path)==pins[str(path)]
  info=subprocess.check_output([b['ocamlobjinfo'],str(path)],text=True,timeout=15);imports={n:h for h,n in pat.findall(info)}
  assert imports[unit]==expectedcrc[unit]
  for name,h in imports.items():assert expectedcrc[name]==h;comparisons+=1
  e=dict(unit=unit,path=str(path),sha256=sha(path),self_crc=imports[unit],import_count=len(imports))
  if e not in selected:selected.append(e)
bc=q['active_preservation'];assert sha(bc['reviewer'])==bc['reviewer_sha256']=='402b4f47c27171ff6da24ec5b4a2ea1f2e756e791ae98a87fb2a713597fe78af'
assert sha(bc['expected_report'])==bc['expected_report_sha256']=='e04bfaea60548d9359c468d41cc949c777d51e82624d2826533cb111e394e833'
parents=None
if args.live_readback:
 po=T/'current14.json';r=subprocess.run([sys.executable,bc['reviewer'],'--output',str(po)],capture_output=True,text=True,timeout=120)
 assert r.returncode==0,(r.stdout,r.stderr);assert sha(po)==bc['expected_report_sha256'];parents=load(po)
 assert parents['native_count']==14 and parents['linux_terminal_count']==48 and len(parents['complete_failed_request_chain'])==5
for directory in [plan['request_directory'],plan['new_session_directory']]:assert not Path(directory).exists()
# The original prebuild checks above are retained; replace only output absence
# with authentication of the actual three compiler products and their ABIs.
CP=L/'hol-native-promise-protocol-controls-v7-build-attempt1-checkpoint.json';WP=L/'hol-native-promise-protocol-controls-v7-build-attempt1-wrapper.json'
assert sha(CP)=='930f279b994866c6b6a36500497f76a00e3006840144b20eee3f9765085f2b5e'and sha(WP)=='138f156a769aaefb9db3703ef3c90b3d70e863338c6d64c4e9e2eeb52924554e'
cc=load(CP);cw=load(WP)
assert cw['helper_exit_code']==0 and cw['helper_reaped']and cw['raw_checkpoint_sha256']==cw['durable_checkpoint_sha256']==sha(CP)
assert sha(cw['raw_checkpoint'])==sha(CP)and sha(cw['stdoutstderr'])==cw['stdoutstderr_sha256']
assert cc['status']=='native_promise_protocol_controls_built_not_executed'and cc['kernel_or_session_not_executed']and cc['native_live_retained']==14
assert cc['preservation_readback_sha256']==bc['expected_report_sha256']and sha(cc['preservation_readback'])==bc['expected_report_sha256']
for f,h in cc['artifacts'].items():assert sha(f)==h
assert len(cc['commands'])==len(cc['new_source_outputs'])==len(commands)==3
for item,command in zip(cc['commands'],commands):
 assert item['command']==command and item['passed']and item['exit_code']==0 and item['remaining_group']==item['cleanup']==[]and item['guard_stop']is None and item['exception']is None
 assert item['prelaunch_free_floor_kib']==3145728 and item['deadline_seconds']==30 and item['group_rss_cap_kib']==1048576 and item['minimum_free_kib']>=2097152 and item['minimum_free_percent']>=20
 assert sha(item['log'])==item['log_sha256']
spec=importlib.util.spec_from_file_location('reader',b['object_reader']);reader=importlib.util.module_from_spec(spec);spec.loader.exec_module(reader)
control_crcs=dict(expectedcrc);control_crcs.update({x['unit']:x['self_crc']for x in cc['new_source_outputs']});control_comparisons=0;actual=[]
for item,src in zip(cc['new_source_outputs'],q['controls']):
 assert item['unit']==src['unit']and dict(path=item['source'],sha256=item['source_sha256'])==src['source']
 assert Path(item['compiled_source']).read_bytes()==Path(item['source']).read_bytes()
 raw=Path(item['cmo']).read_bytes();desc=reader.unit(reader.Decoder(raw[int.from_bytes(raw[12:16],'big'):]).decode());assert desc==item['descriptor']
 assert not set(desc['required_initializers']+desc['relocation_get_compunits'])&set(b['forbidden_required_initialized_globals'])
 for kind in ['source','cmo','cmi']:assert sha(item[kind])==item[kind+'_sha256']
 for kind in ['cmo','cmi']:
  path=Path(item[kind]);text=subprocess.check_output([b['ocamlobjinfo'],str(path)],text=True,timeout=15);assert text==Path(str(path)+'.objinfo.txt').read_text();imports={n:h for h,n in pat.findall(text)}
  assert imports[item['unit']]==item['self_crc']
  if kind=='cmo':assert imports==item['imports']
  for name,h in imports.items():assert control_crcs[name]==h,(item['unit'],name);control_comparisons+=1
 actual.append(dict(unit=item['unit'],cmo_sha256=item['cmo_sha256'],cmi_sha256=item['cmi_sha256'],self_crc=item['self_crc'],descriptor=desc))
aud=next(x for x in cc['new_source_outputs']if x['unit']=='Native_promise_protocol_export_audit')
assert aud['imports']['Source_actual_promise_protocol']==v['self_crc']=='86eaf88775fd683c96ce3b17e795603a'
result=dict(actual_controls=actual,actual_control_crc_comparisons=control_comparisons,actual_control_receipt_sha256=sha(CP),actual_control_wrapper_sha256=sha(WP),all_three_compilers_and_helper_exits_reaped=True,auditor_imports_actual_source_crc=True,status='actual_three_residual_controls_artifact_review_passed_no_proof',reviewer_sha256=sha(__file__),proposal_sha256=sha(P),plan_sha256=sha(planp),builder_sha256=sha(q['builder']),pins=len(pins),source_artifact_review_sha256=sha(arpath),source_self_crc=v['self_crc'],source_compiler_and_helper_exits_reaped=True,controls_count=3,exact_auditor_source_byte_unchanged=True,expected21_conclusion_strings_equal_stage_source=True,old_auditor_object_not_reused=True,admission_server_only_nonce_path_changes=True,builder_only_proposal_filename_change=True,compiler_environment_monitors_reap_and_guards_unchanged=True,control_limits=limits,future_proof_limits_unchanged='6GiB/180s/1GiB/2GiB/20%',exact_compile_commands=commands,selected_first_found_interfaces=selected,selected_interface_crc_comparisons=comparisons,current_native_boundary=parents,live_readback_skipped=not args.live_readback,all_previous_artifacts_preserved=True,no_compiler_proof_fifo_signal_or_parent_action=True)
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(dict(status=result['status'],output=str(out),sha256=sha(out)),indent=2))
