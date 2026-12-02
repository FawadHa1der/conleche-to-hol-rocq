"""Read-only exact artifact/control review. No compiler, linker, proof or FIFO operation."""
from pathlib import Path
import argparse,ast,hashlib,importlib.util,json,re,subprocess
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for chunk in iter(lambda:f.read(1048576),b''):h.update(chunk)
 return h.hexdigest()
def load(name,h):
 p=L/name;assert sha(p)==h,(name,sha(p));return p,json.loads(p.read_text())
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);ap.add_argument('--live-readback',action='store_true');opts=ap.parse_args()
out=Path(opts.output);assert not out.exists()
P,b=load('hol-native-promise-protocol-controls-build-proposal-v1.json','a169de7080a62bce831e2434be54ee3858bad0980d1b261936820de5d4b828d4')
Q,plan=load('hol-native-promise-protocol-control-plan-v1.json','3136948524d02575581d0262c9d20820be6430be5be42e3b1e63d61d4338c589')
M,actual=load('hol-native-promise-protocol-control-artifact-map-v1.json','f4472a6c11358f10d1f3748dfac2b25996c99540b68c79782a90b9cfd4618c72')
BP,base=load('hol-native-fresh-table-inputs-controls-build-proposal-v1.json','0fbf6410ff48305836c2ae374cc95b52ade2e60d55e86cffaa5ef144b4e01a04')
BQ,bplan=load('hol-native-fresh-table-inputs-control-plan-v1.json','5c2a38d2baa52a219666622f99d21ff7d8908eb1a70551593d42f8d29d455efa')
SP,source=load('hol-native-promise-protocol-build-proposal-v3.json','63d478f27b50909e40eb057933e13e594461671c3f92bfd88ca0a0b2d5c99eeb')
RP,repair=load('hol-native-promise-protocol-numconv-repair-plan-v1.json','42b0104036be2d32cc04d66a4db6e97bee42b3cddb5b30bd71cf73afd2a42d50')
CP,compiled=load('hol-native-promise-protocol-build-attempt3-checkpoint.json','8a2cc26d1404e28a48d83b571c373adc4001ae0046db27bf6140d3943e751a6c')
assert compiled['status']=='native_promise_protocol_source_built_not_executed'and compiled['kernel_or_session_not_executed']
assert len(compiled['commands'])==1 and len(compiled['new_source_outputs'])==1
command=compiled['commands'][0]
assert command['passed']and command['exit_code']==0 and not command['remaining_group']and not command['cleanup']and command['exception']is None and command['guard_stop']is None
assert command['command']==source['new_sources'][0]['command']and sha(command['log'])==command['log_sha256']
v=compiled['new_source_outputs'][0];assert v['unit']=='Source_actual_promise_protocol'
assert v['self_crc']=='75472e621595c44712b95ba1aec852e3'
for field in ['cmo','cmi','source']:assert sha(v[field])==v[field+'_sha256']
assert sha(v['compiled_source'])==v['source_sha256']==repair['new_source_sha256']=='2232ab7abbe93f188dcca2248085f556aa17a3bfcf7c2e2fc9f5038b96825a32'
assert Path(v['compiled_source']).read_bytes()==Path(v['source']).read_bytes()
original=Path(repair['original_source']);assert sha(original)==repair['original_source_sha256']=='650c3ac42c26d4c605b033d9b8363832c89558603b3c09893789f0e93f3d9b5d'
a=original.read_text();z=Path(v['source']).read_text()
assert a.count(repair['exact_old_fragment'])==1 and a.replace(repair['exact_old_fragment'],repair['exact_new_fragment'])==z
statements=re.findall(r'(?m)^let (SOURCE_\w+) = prove\s*\(\s*`([^`]*)`',z)
assert statements==re.findall(r'(?m)^let (SOURCE_\w+) = prove\s*\(\s*`([^`]*)`',a)and len(statements)==21
assert [dict(name=n,statement=t,sha256=hashlib.sha256(t.encode()).hexdigest())for n,t in statements]==repair['theorem_statements']
assert re.findall(r'^ "([A-Z0-9_]+)",',z,re.M)==repair['planned_exports']
assert re.findall(r'^open (\w+);;',z,re.M)==['Con_leche','Source_table_records']
assert not re.search(r'\b(?:new_axiom|mk_thm|CHEAT_TAC|Obj\.magic)\b',z)
for row in repair['preserved_attempts']:assert sha(row['path'])==row['sha256']
stop=json.loads((L/'hol-native-promise-protocol-build-attempt2-source-stop.json').read_text())
for row in stop['attempt_files']:assert sha(row['path'])==row['sha256']and Path(row['path']).read_text()==row['text']
assert stop['compiler_actual_exit_code']==2 and stop['no_initializer_or_proof_or_parent_action']
assert plan['control_sources']and b['control_plan']==str(Q)and b['control_plan_sha256']==sha(Q)
assert actual['proposal']==str(P)and actual['proposal_sha256']==sha(P)and actual['checkpoint_sha256']==sha(CP)
assert plan['fresh_source_outputs']==[v]and plan['fresh_source_build_receipt_sha256']==sha(CP)
assert b['actual_fresh_source_build']==str(CP)and b['actual_fresh_source_build_sha256']==sha(CP)
assert plan['source_repair_plan']==str(RP)and plan['source_repair_plan_sha256']==sha(RP)
assert plan['old_parent_identity']==b['parent_identity']==source['parent_identity']==bplan['old_parent_identity']
assert plan['old_parent_identity']['pid']==3731 and plan['old_baseline_units']==429
for k in ['old_checkpoint','old_checkpoint_sha256','root_endpoint_review','root_endpoint_review_sha256','old_session_directory','root_save_commit']:assert plan[k]==bplan[k]
assert sha(plan['old_checkpoint'])==plan['old_checkpoint_sha256']and sha(plan['root_endpoint_review'])==plan['root_endpoint_review_sha256']
assert plan['new_baseline_units']==429+1+3==433 and plan['proof_units']==1 and plan['helper_units']==0 and plan['closed_exports']==21
assert plan['all61_parents_retained']and b['all61_parents_retained']and plan['no_proof_or_compile_grant']
assert sha(plan['retained_parent_manifest'])==plan['retained_parent_manifest_sha256']=='7f2d6e7e3f51f3e4449dd831ec27effe46d2fde98e26285087b54a37e13747e4'
assert plan['expected_exports']==['Source_actual_promise_protocol.'+n for n in repair['planned_exports']]
assert plan['expected_fresh_log_markers']==['[SOURCE ACTUAL PROMISE PROTOCOL VERIFIED] '+n+'\n'for n in repair['planned_exports']]
assert plan['historical_verified_markers']==[]
assert len(b['forbidden_required_initialized_globals'])==12
assert b['forbidden_required_initialized_globals']==source['forbidden_required_initialized_globals']==base['forbidden_required_initialized_globals']
assert plan['future_uninitialized_globals']==b['forbidden_required_initialized_globals']+['Native_promise_protocol_server']
assert len(plan['nonce'])==48 and plan['nonce']!=bplan['nonce']
assert sha(b['builder'])==b['builder_sha256']=='6e59c046c9f910ae5d59642bdd4ce252913a8f6140fcc2cff33455d0d4bc8e6a'
assert sha(base['builder'])==base['builder_sha256']=='17faba86dda185344beafdae0553312d5d686927c85affa6cc2f98efa216d10e'
builder=Path(b['builder']).read_text();ast.parse(builder)
assert builder.replace(P.name,BP.name).replace('native_promise_protocol_controls_built_not_executed','native_fresh_table_inputs_controls_built_not_executed')==Path(base['builder']).read_text()
for k in ['compile_environment','limits','preprocessor','ocamlobjinfo','object_reader','parent_identity']:assert b[k]==base[k],k
assert b['limits']==dict(seconds_per_command=30,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
expected=dict(source['expected_interface_crcs']);expected[v['unit']]=v['self_crc'];assert b['expected_interface_crcs']==expected
available=sorted(set(source['new_sources'][0]['available_globals'])|{v['unit']});assert len(available)==418
assert not set(available)&set(b['forbidden_required_initialized_globals'])
assert len(b['new_sources'])==len(plan['control_sources'])==3
for item,prior,control in zip(b['new_sources'],base['new_sources'],plan['control_sources']):
 assert item['available_globals']==available and not item['uses_reviewed_original_camlp5']
 assert item['unit']==prior['unit'].replace('Native_fresh_table_inputs','Native_promise_protocol')
 assert item['compiled_name']==item['unit'].lower()+'.ml'
 assert item['source']==control['path']and sha(item['source'])==item['source_sha256']==control['sha256']
 assert Path(control['path']).read_text()==control['text']and sha(control['template'])==control['template_sha256']
 text=Path(control['template']).read_text().replace(bplan['nonce'],plan['nonce']).replace(bplan['request_directory'],plan['request_directory']).replace(bplan['new_session_directory'],plan['new_session_directory']).replace('NATIVE FRESH TABLE INPUTS','NATIVE PROMISE PROTOCOL').replace('native_fresh_table_inputs','native_promise_protocol')
 if control['kind']=='export-audit':
  text=text.replace('Source_projection_accepted_table_entries_exact','Source_actual_promise_protocol').replace('source_projection_accepted_table_entries_exact_theorems','source_actual_promise_protocol_theorems').replace('List.length exports <> 1','List.length exports <> 21').replace('names) <> 1','names) <> 21').replace('closed_exports=1 ','closed_exports=21 ')
 assert text==control['text']
 assert not re.search(r'\b(?:new_axiom|mk_thm|CHEAT_TAC|Obj\.magic|prove)\b',text)
 cmd=[arg.replace(base['build_directory'],b['build_directory']).replace(str(R/'.proof-native/hol-restoration-v1/fresh-table-inputs-build-v2'),source['build_directory']).replace('native_fresh_table_inputs','native_promise_protocol')for arg in prior['command']]
 assert item['command']==cmd and '-pp'not in cmd and '-cmi-file'not in cmd
 assert 'Source_context_exact'not in item['available_globals']and 'Source_projection_accepted_table_entries_exact'not in item['available_globals']
audit=plan['control_sources'][1]['text']
assert 'hyp th <> [] || frees (concl th) <> []'in audit and 'List.length actual <> 3' in audit
assert 'Native_core_audit.native_core_expected_axioms'in audit and 'Native_foundation_export_audit.native_export_term'in audit
for path,h in b['pinned_files'].items():assert sha(path)==h,('changed input',path)
for path,h in source['pinned_files'].items():assert b['pinned_files'][path]==h
for provider in repair['direct_initialized_providers']:
 for pathkey,hkey in [('accepted_proposal','proposal_sha256'),('accepted_receipt','receipt_sha256'),('root_review','root_review_sha256')]:assert sha(provider[pathkey])==provider[hkey]
 for path,h in provider['triples'].items():assert sha(path)==h
con=next(x for x in repair['direct_initialized_providers']if x['unit']=='Con_leche');assert 'checker5-warm-attempt3'in con['accepted_receipt']
pat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M);comparisons=0
for row in actual['actual_objects']:
 assert sha(row['path'])==row['sha256']and sha(row['objinfo_path'])==row['objinfo_sha256']
 text=subprocess.check_output([b['ocamlobjinfo'],row['path']],text=True,timeout=15)
 assert text==row['objinfo_text']==Path(row['objinfo_path']).read_text()
 imports={n:h for h,n in pat.findall(text)};assert imports==row['imports']and imports[v['unit']]==v['self_crc']
 for n,h in imports.items():assert expected[n]==h,(row['kind'],n,h);comparisons+=1
assert comparisons==actual['actual_cmo_cmi_crc_comparisons']==598
spec=importlib.util.spec_from_file_location('reader',b['object_reader']);reader=importlib.util.module_from_spec(spec);spec.loader.exec_module(reader)
raw=Path(v['cmo']).read_bytes();desc=reader.unit(reader.Decoder(raw[int.from_bytes(raw[12:16],'big'):]).decode())
assert desc==v['descriptor']==actual['actual_descriptor']
needed=sorted(set(desc['required_initializers']+desc['relocation_get_compunits']))
assert needed==actual['required_initialized_globals']==['Hol_fast','Stdlib','Stdlib__List','Stdlib__Printf']
assert set(needed)<=set(source['new_sources'][0]['available_globals'])and not set(needed)&set(b['forbidden_required_initialized_globals'])
cmd=b['new_sources'][0]['command'];dirs=[Path(cmd[i+1])for i,arg in enumerate(cmd)if arg=='-I'];selected=[];selected_count=0
for row in actual['selected_first_found_interfaces']:
 unit=row['unit'];candidates=[directory/(unit.lower()+'.cmi')for directory in dirs if(directory/(unit.lower()+'.cmi')).exists()];assert candidates
 path=candidates[0];assert str(path)==row['path']and sha(path)==row['sha256']==b['pinned_files'][str(path)]
 text=subprocess.check_output([b['ocamlobjinfo'],str(path)],text=True,timeout=15);imports={n:h for h,n in pat.findall(text)}
 assert imports[unit]==row['expected_self_crc']==expected[unit]
 for n,h in imports.items():assert expected[n]==h,(unit,n,h);selected_count+=1
 selected.append(dict(**row,imports=imports,objinfo_text=text))
parents=None
if opts.live_readback:
 q=L/'hol-native-fresh-table-inputs-retained-parents-review-v1.py';assert sha(q)=='b86a7e99bfb4cc059838b0d641fba7ecee1a4da11894a737e9233e1a4443191b'
 r=L/'hol-native-fresh-table-inputs-retained-parents-review-v1.json';assert sha(r)=='291bad97246698d96577f968152d6854c4ce6d6a28af9a1cff5716104fdcf186'
 run=subprocess.run(['python3',str(q)],capture_output=True,text=True,check=True,timeout=120);parents=json.loads(run.stdout)
 assert parents==json.loads(r.read_text())and parents['all_retained']==61
for path in [b['build_directory'],plan['request_directory'],plan['new_session_directory']]:assert not Path(path).exists(),path
result=dict(status='promise_actual_artifact_and_three_controls_prebuild_passed_no_compiler_or_proof',proposal_sha256=sha(P),control_plan_sha256=sha(Q),artifact_map_sha256=sha(M),reviewer_sha256=sha(__file__),source_compile_receipt_sha256=sha(CP),
 all21_statements_unchanged=True,original_failures_preserved=True,pinned_files=len(b['pinned_files']),source_cmo_cmi_crc_comparisons=comparisons,actual_required_globals=needed,selected_interfaces=selected,selected_interface_crc_comparisons=selected_count,
 control_templates_exact=True,builder_monitor_cleanup_unchanged=True,guards=b['limits'],three_controls_not_built=True,theorem_initializers_unexecuted=True,expected_closed_exports=21,expected_source_axioms=3,selected_baseline3731_429_unchanged=True,prospective_baseline_units=433,
 all61_retained=parents,live_readback_skipped=not opts.live_readback,old_interface_provenance_limits_preserved=True,no_compiler_proof_link_fifo_signal_or_parent_mutation=True)
assert not out.exists();out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(dict(status=result['status'],report=str(out),sha256=sha(out)),indent=2))
