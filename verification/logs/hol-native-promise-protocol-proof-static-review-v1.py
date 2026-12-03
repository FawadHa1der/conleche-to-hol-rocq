"""Read-only exact first promise proof admission. No compiler, proof, FIFO or signal.
The optional live checks authenticate the native429 endpoint and13 surviving native
parents while preserving48 terminal Linux identities; no old all61-live claim.
"""
from pathlib import Path
import argparse,ast,difflib,hashlib,importlib.util,json,re,subprocess
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def load(p):return json.loads(Path(p).read_text())
def checked(cmd,timeout=120):return subprocess.check_output(cmd,text=True,timeout=timeout)
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);ap.add_argument('--skip-live-parent-readback',action='store_true');opts=ap.parse_args();out=Path(opts.output);assert not out.exists()
P=L/'hol-native-promise-protocol-proof-proposal-v1.json';assert sha(P)=='a62ba9eb7a411fc6b19a3d72b34bbf2ab3fd280cff741c25997d26ab6da261dc';p=load(P)
for f,h in p['pinned_files'].items():assert sha(f)==h,('changed pin',f)
basep=L/'hol-native-fresh-table-inputs-proof-proposal-v1.json';assert sha(basep)=='ffba0f8ce1b290e5801f362567c6327a28011923754c102c8c80b3860bd14b63';base=load(basep)
runner=Path(p['runner']);assert sha(runner)==p['runner_sha256']=='38fbaa94ac0f68dc2f4e45cfc54c3317889b8e3cf7d0949140ab99743de5095a'
assert sha(p['runner_template'])==p['runner_template_sha256']==base['runner_sha256']=='ceb7fc3ff6c3690b9af90848f3ab95fe729ed791412020cf93b0ffa5c4e2962f'
original=Path(base['runner']).read_text()
expected=original.replace('Review-gated first fresh table-input theorem execution.','Review-gated first21 fresh promise-protocol theorem executions.').replace('hol-native-fresh-table-inputs-proof-proposal-v1.json',P.name).replace('native_fresh_table_inputs_proof','native_promise_protocol_proof').replace('FRESH TABLE INPUTS','PROMISE PROTOCOL').replace('closed_exports=1,','closed_exports=21,')
a="subprocess.run([d['python'],d['queue_boundary_verifier']],check=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=30)"
b="boundary_run=subprocess.run([d['python'],d['queue_boundary_verifier']],check=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=30)\nboundary=json.loads(boundary_run.stdout);assert boundary['native_count']==13 and boundary['linux_terminal_count']==48 and boundary['selected_parent']==old"
assert expected.count(a)==1;expected=expected.replace(a,b)
a="limits=d['limits'],old_parent_never_signalled=True,linux_parents_untouched=True,initial_host_sample=initial)"
b="limits=d['limits'],old_parent_never_signalled=True,native13_preserved=True,linux48_terminal_historical=True,linux_liveness_or_restoration_claim=False,\n preservation_boundary=boundary,initial_host_sample=initial)"
assert expected.count(a)==1;expected=expected.replace(a,b)
assert runner.read_text()==expected;ast.parse(expected)
assert sha(p['runner_diff'])==p['runner_diff_sha256']
assert Path(p['runner_diff']).read_text()==''.join(difflib.unified_diff(original.splitlines(True),expected.splitlines(True),fromfile=base['runner'],tofile=str(runner)))
assert p['limits']==base['limits']==dict(seconds=180,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
assert p['complete_writer_source']==base['complete_writer_source']and p['complete_writer_sha256']==base['complete_writer_sha256']and p['cleanup_boundary']==base['cleanup_boundary']
assert p['old_idle_verifier']==base['old_idle_verifier']and p['old_checkpoint']==base['old_checkpoint']and p['old_checkpoint_sha256']==base['old_checkpoint_sha256']
wrapper=Path(p['queue_boundary_verifier']);assert sha(wrapper)==p['queue_boundary_verifier_sha256']=='91ca18ac387e1cacd22000076708a44b9ca0d8fd17c4e847a6b29db74202e1c2';ast.parse(wrapper.read_text())
assert p['retained_parents_verifier']==str(L/'hol-native-parent-preservation-after-container-exit-review-v1.py')and sha(p['retained_parents_verifier'])==p['retained_parents_verifier_sha256']=='9cb04cc11fea2d694e93f7005897c8d97411600f62a25844f8c8eeeecd7be120'
assert sha(p['preservation_revision'])==p['preservation_revision_sha256']=='155b3ab0044392a8e25afe608ceac17a9fc4a1aaa53a025a0c04968e071d0b0c'
BP=Path(p['controls_build_proposal']);assert sha(BP)==p['controls_build_proposal_sha256']=='ee503cc4e8f4558d4935bab6bc2833d0418eb24105a9261578bc8673d08a47f3';bp=load(BP);plan=load(bp['control_plan'])
assert bp['limits']==dict(seconds_per_command=30,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=3145728)
C=Path(p['build_receipt']);assert sha(C)==p['build_receipt_sha256']=='f12a5e2f62c8d967ee9359b9e70ab5fbac4ef5eb2804b21c85fa8f9317f37adf';c=load(C)
F=Path(p['fresh_source_build_receipt']);assert sha(F)==p['fresh_source_build_receipt_sha256']=='8a2cc26d1404e28a48d83b571c373adc4001ae0046db27bf6140d3943e751a6c';fresh=load(F)
assert c['status']=='native_promise_protocol_controls_built_not_executed'and c['proposal_sha256']==sha(BP)and c['kernel_or_session_not_executed']
assert c['native_live_retained']==13 and c['linux_terminal_historical']==48 and not c['linux_liveness_or_restoration_claim']
assert fresh['status']=='native_promise_protocol_source_built_not_executed'and fresh['kernel_or_session_not_executed']and len(fresh['new_source_outputs'])==1
for f,h in bp['pinned_files'].items():assert p['pinned_files'][f]==h
for f,h in c['artifacts'].items():assert sha(f)==h and p['pinned_files'][f]==h
assert sha(c['preservation_readback'])==c['preservation_readback_sha256'];preservation=load(c['preservation_readback']);assert preservation['native_count']==13 and preservation['linux_terminal_count']==48
assert len(c['commands'])==len(c['new_source_outputs'])==3
for x,n in zip(c['commands'],bp['new_sources']):
 assert x['command']==n['command']and '-pp'not in x['command']and x['passed']and x['exit_code']==0 and x['remaining_group']==x['cleanup']==[]and x['guard_stop']is None and x['exception']is None
 assert x['group_rss_cap_kib']==1048576 and x['prelaunch_free_floor_kib']==3145728 and x['deadline_seconds']==30
 assert x['seconds']<=30 and x['peak_group_rss_kib']<=1048576 and x['minimum_free_kib']>=2097152 and x['minimum_free_percent']>=20 and sha(x['log'])==x['log_sha256']
repairpath=L/'hol-native-promise-protocol-numconv-repair-plan-v1.json';assert sha(repairpath)=='42b0104036be2d32cc04d66a4db6e97bee42b3cddb5b30bd71cf73afd2a42d50';repair=load(repairpath)
x=fresh['new_source_outputs'][0];source=Path(x['source']);assert sha(source)==repair['new_source_sha256']=='2232ab7abbe93f188dcca2248085f556aa17a3bfcf7c2e2fc9f5038b96825a32'
assert sha(repair['original_source'])==repair['original_source_sha256'];oldsource=Path(repair['original_source']).read_text()
assert oldsource.replace(repair['exact_old_fragment'],repair['exact_new_fragment'])==source.read_text()
statements=re.findall(r'(?m)^let (SOURCE_\w+) = prove\s*\(\s*`([^`]*)`',source.read_text())
assert statements==re.findall(r'(?m)^let (SOURCE_\w+) = prove\s*\(\s*`([^`]*)`',oldsource)and len(statements)==21
assert re.findall(r'^open (\w+);;',source.read_text(),re.M)==['Con_leche','Source_table_records']
assert not re.search(r'\b(?:new_axiom|mk_thm|CHEAT_TAC|Obj\.magic)\b',source.read_text())
for provider in repair['direct_initialized_providers']:
 for pk,hk in [('accepted_proposal','proposal_sha256'),('accepted_receipt','receipt_sha256'),('root_review','root_review_sha256')]:assert sha(provider[pk])==provider[hk]
 for f,h in provider['triples'].items():assert sha(f)==h
assert 'checker5-warm-attempt3'in next(x for x in repair['direct_initialized_providers']if x['unit']=='Con_leche')['accepted_receipt']
for item in plan['control_sources']:
 assert sha(item['path'])==item['sha256']and Path(item['path']).read_text()==item['text']
 assert not re.search(r'\b(?:new_axiom|mk_thm|CHEAT_TAC|Obj\.magic|prove)\b',item['text'])
audit=plan['control_sources'][1]['text'];assert 'List.length exports <> 21'in audit and 'hyp th <> [] || frees (concl th) <> []'in audit
assert 'List.length actual <> 3'in audit and 'Native_core_audit.native_core_expected_axioms'in audit and 'Native_foundation_export_audit.native_export_term'in audit
expected=dict(bp['expected_interface_crcs']);built={}
spec=importlib.util.spec_from_file_location('reader',bp['object_reader']);reader=importlib.util.module_from_spec(spec);spec.loader.exec_module(reader)
def desc(path):
 raw=Path(path).read_bytes();return reader.unit(reader.Decoder(raw[int.from_bytes(raw[12:16],'big'):]).decode())
for x,n in zip(c['new_source_outputs'],bp['new_sources']):
 assert x['unit']==n['unit']and x['source']==n['source']and x['source_sha256']==n['source_sha256']
 for k in ['source','cmo','cmi']:assert sha(x[k])==x[k+'_sha256']
 assert sha(x['compiled_source'])==x['source_sha256']and desc(x['cmo'])==x['descriptor']and x['unit']not in expected
 expected[x['unit']]=x['self_crc'];built[x['unit']]=x
old=load(p['old_checkpoint']);assert sha(p['old_checkpoint'])==p['old_checkpoint_sha256']==plan['old_checkpoint_sha256']
assert old['new_parent_identity']==p['old_parent_identity']==plan['old_parent_identity']and p['old_parent_identity']['pid']==3731 and len(old['new_baseline_units'])==429
for k in ['old_session_directory','request_directory','new_session_directory','nonce']:assert p[k]==plan[k]
B=Path(bp['build_directory']);objects=[str(B/'native_promise_protocol_admission.cmo')]+[x['cmo']for x in fresh['new_source_outputs']]+[str(B/'native_promise_protocol_export_audit.cmo'),str(B/'native_promise_protocol_server.cmo')]
assert p['load_objects']==objects and len(objects)==4
assert p['expected_exports']==plan['expected_exports']==['Source_actual_promise_protocol.'+n for n in repair['planned_exports']]
assert p['required_fresh_log_markers']==plan['expected_fresh_log_markers']and p['historical_fresh_log_markers']==[]and len(p['expected_exports'])==21
assert p['preserved_proof_attempts']==[]and p['future_new_parent_not_yet_created']
req='\t'.join(objects)+'\n';assert len(req.encode())==p['request_bytes']==668 and hashlib.sha256(req.encode()).hexdigest()==p['request_sha256']and req.count('\n')==1
forbidden=set(p['uninitialized_globals_excluded_from_load_requirements']);assert forbidden==set(bp['forbidden_required_initialized_globals'])and len(forbidden)==12
available=set(old['new_baseline_units'])-forbidden;pat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M);freshmap={x['unit']:x for x in fresh['new_source_outputs']};comparisons=0;loaded=[];details=[]
for f in objects:
 path=Path(f);d=desc(path);u=d['name'];required=set(d['required_initializers']+d['relocation_get_compunits'])
 if u=='Source_actual_promise_protocol':required|={'Con_leche','Source_table_records'}
 assert required<=available and not(required&forbidden),(u,sorted(required-available));imps={}
 for ext,pp in [('cmo',path),('cmi',path.with_suffix('.cmi'))]:
  text=checked([bp['ocamlobjinfo'],str(pp)],15);imps[ext]={name:h for h,name in pat.findall(text)}
  for name,h in imps[ext].items():assert expected[name]==h,(u,name);comparisons+=1
 assert imps['cmo'][u]==imps['cmi'][u]and not(forbidden&set(imps['cmo']))
 row=(built|freshmap)[u];assert imps['cmo']==row['imports']and imps['cmo'][u]==row['self_crc']and d==row['descriptor']and sha(path)==row['cmo_sha256']and sha(path.with_suffix('.cmi'))==row['cmi_sha256']
 available.add(u);loaded.append(u);details.append(dict(unit=u,self_crc=imps['cmo'][u],required_initialized_and_quotation_units=sorted(required),cmo_sha256=sha(path),cmi_sha256=sha(path.with_suffix('.cmi'))))
assert sorted(available|forbidden)==p['expected_baseline_units']and len(p['expected_baseline_units'])==433
assert p['new_parent_uninitialized_globals_for_future_admission']==plan['future_uninitialized_globals']and len(plan['future_uninitialized_globals'])==13
boundary=None
if not opts.skip_live_parent_readback:
 boundary=json.loads(checked([p['python'],p['queue_boundary_verifier']],120))
 assert boundary['baseline_units']==429 and boundary['source_axioms']==3 and boundary['selected_parent']==p['old_parent_identity']and boundary['native_count']==13 and boundary['linux_terminal_count']==48
for directory in [p['request_directory'],p['new_session_directory']]:assert not Path(directory).exists()
result=dict(status='first_promise21_proof_static_review_passed_no_request',proposal_sha256=sha(P),reviewer_sha256=sha(__file__),pins=len(p['pinned_files']),fresh_proof_units=1,helper_units=0,objects=4,units_loaded_in_order=loaded,object_details=details,expected_exports=21,required_fresh_source_markers=21,historical_fresh_markers=0,prospective_baseline_units=433,request_bytes=668,self_import_crc_comparisons=comparisons,direct_hypotheses_and_frees_audit=True,exact_three_axiom_audit=True,three_control_compiler_exits_and_reaps_verified=True,actual_control_compile_admission_kib=3145728,proof_admission_kib=6291456,
 build_receipt_sha256=sha(C),source_build_receipt_sha256=sha(F),all21_source_statements_preserved=True,explicit_con_leche_checker5_provenance_verified=True,exact_old_parent=p['old_parent_identity'],current_native_boundary=boundary,live_readback_skipped=opts.skip_live_parent_readback,
 limits=p['limits'],monitor_handshake_complete_writer_and_cleanup_unchanged=True,exact_runner_diff_verified=True,readiness='Static review only. No runner or memory admission invoked; separate root grant and fresh6GiB proof admission remain required.',no_compile_proof_fifo_or_parent_mutation=True,scope=p['scope'],timing=p['timing'])
assert not out.exists();out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(dict(status=result['status'],report=str(out),sha256=sha(out)),indent=2))
