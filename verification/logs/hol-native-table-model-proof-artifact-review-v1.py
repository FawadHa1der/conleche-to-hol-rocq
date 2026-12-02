"""Full read-only admission review of three fresh table-model proofs.
No runner, compiler, initializer, FIFO or parent signal is invoked.
"""
from pathlib import Path
import argparse,ast,hashlib,importlib.util,json,re,subprocess,sys,tempfile,difflib
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def load(p):return json.loads(Path(p).read_text())
def readcmd(cmd,timeout=120):return subprocess.check_output(cmd,text=True,timeout=timeout)
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);a=ap.parse_args();out=Path(a.output);assert not out.exists()
P=L/'hol-native-table-model-proof-proposal-v3.json';assert sha(P)=='cc5a9dfae0a3b0a89840b3cf815d4c89442fe01a6bab3f7ddac129cd92a7dfb4';p=load(P)
for f,h in p['pinned_files'].items():assert sha(f)==h,('changed pin',f)
D=p['derivation'];OP=Path(D['original_proof_proposal']);assert sha(OP)==D['original_proof_proposal_sha256'];oldp=load(OP);OR=Path(oldp['runner']);assert sha(OR)==oldp['runner_sha256']==D['original_runner_sha256']
runner=Path(p['runner']);assert sha(runner)==p['runner_sha256']=='b1d634b0ea7fd09ede415963c20dfa8c29688cd2997462675e7fb13d79221efc'
expected=OR.read_text().replace('Review-gated first fresh table-input theorem execution.','Review-gated first three table-model theorem executions.').replace('native_fresh_table_inputs_proof','native_table_model_proof').replace(OP.name,P.name).replace('FRESH TABLE INPUTS','TABLE MODEL').replace('STATIC FOURTH32','FRESH TABLE INPUTS').replace('closed_exports=1','closed_exports=3').replace('subprocess,time,traceback','subprocess,time,traceback,tempfile')
block="""# Explicit approved13-native/48-terminal preservation gate, after all artifact/endpoint reads.
# No old61-live observation is substituted for this current readback.
preservation=d['active_preservation']
preservation_dir=Path(tempfile.mkdtemp(prefix='conleche-table-model-proof-preservation-'))
preservation_output=preservation_dir/'readback.json'
preservation_run=subprocess.run([d['python'],preservation['reviewer'],'--output',str(preservation_output)],
    stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=240)
(preservation_dir/'stdoutstderr.log').write_text(preservation_run.stdout)
print('PRESERVATION READBACK '+json.dumps(dict(exit_code=preservation_run.returncode,
    report=str(preservation_output),log=str(preservation_dir/'stdoutstderr.log'))),flush=True)
assert preservation_run.returncode==0,preservation_run.stdout
assert sha(preservation_output)==preservation['expected_report_sha256']
preservation_readback=json.loads(preservation_output.read_text())
assert preservation_readback['native_count']==13 and preservation_readback['linux_terminal_count']==48
assert preservation_readback['linux_live_count_claimed']==0
assert any(x['identity']==old and x['baseline_units']==434 for x in preservation_readback['native_parents'])
"""
marker="initial=host();assert initial['actual_free_kib']>=6291456 and initial['pressure_free_percent']>=20,initial";assert expected.count(marker)==1;expected=expected.replace(marker,block+marker)
marker=" limits=d['limits'],old_parent_never_signalled=True,linux_parents_untouched=True,initial_host_sample=initial)";assert expected.count(marker)==1;expected=expected.replace(marker," limits=d['limits'],old_parent_never_signalled=True,linux_parents_untouched=True,initial_host_sample=initial,\n preservation_readback=str(preservation_output),preservation_readback_sha256=sha(preservation_output),\n native_retained_before_request=13,linux_terminal_historical=48,linux_liveness_or_restoration_claim=False)")
expected=expected.replace("preservation=d['active_preservation']","preservation=d['current_preservation']")
failedblock="# Additive current boundary: the separately reviewed failed promise request on3731.\n# Original13 preservation alone does not authenticate this appended chronological suffix.\nfailed_boundary=d['failure_suffix_revision']\nfailed_boundary_output=preservation_dir/'failed-promise-boundary.json'\nfailed_boundary_run=subprocess.run([d['python'],failed_boundary['reviewer'],'--output',str(failed_boundary_output)],\n    stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=240)\n(preservation_dir/'failed-promise-stdoutstderr.log').write_text(failed_boundary_run.stdout)\nprint('FAILED REQUEST BOUNDARY '+json.dumps(dict(exit_code=failed_boundary_run.returncode,\n    report=str(failed_boundary_output))),flush=True)\nassert failed_boundary_run.returncode==0,failed_boundary_run.stdout\nassert sha(failed_boundary_output)==failed_boundary['expected_report_sha256']\nfailed_boundary_readback=json.loads(failed_boundary_output.read_text())\nassert failed_boundary_readback['native_count']==13 and failed_boundary_readback['linux_terminal_count']==48\nassert failed_boundary_readback['old_parent_ready'] and failed_boundary_readback['authenticated_child_group_absent']\nassert failed_boundary_readback['child_actual_exit_code']==1 and not failed_boundary_readback['new_parent_created']\nassert failed_boundary_readback['no_partial_queue_frame'] and failed_boundary_readback['accepted_exports']==0\n"
needle="initial=host();assert initial['actual_free_kib']>=6291456 and initial['pressure_free_percent']>=20,initial";assert expected.count(needle)==1;expected=expected.replace(needle,failedblock+needle)
needle=" native_retained_before_request=13,linux_terminal_historical=48,linux_liveness_or_restoration_claim=False)";assert expected.count(needle)==1
expected=expected.replace(needle," native_retained_before_request=13,linux_terminal_historical=48,linux_liveness_or_restoration_claim=False,\n failed_promise_boundary_readback=str(failed_boundary_output),failed_promise_boundary_sha256=sha(failed_boundary_output))")
assert runner.read_text()==expected
func=lambda s:{x.name:ast.dump(x,include_attributes=False)for x in ast.parse(s).body if isinstance(x,ast.FunctionDef)}
assert func(runner.read_text())==func(OR.read_text().replace('FRESH TABLE INPUTS','TABLE MODEL').replace('STATIC FOURTH32','FRESH TABLE INPUTS'))
writer=Path(p['complete_writer_source']);assert sha(writer)==p['complete_writer_sha256']==oldp['complete_writer_sha256'];assert func(writer.read_text())['write_complete']==func(runner.read_text())['write_complete']
assert p['cleanup_boundary']==oldp['cleanup_boundary']and p['limits']==oldp['limits']==dict(seconds=180,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
assert runner.read_text().index('preservation_run=subprocess.run')<runner.read_text().index('initial=host()')<runner.read_text().index('Q.mkdir(')<runner.read_text().index('os.open(OD/\'queue\'')
previous=Path(p['metadata_v2_stop']['original_runner']);assert sha(previous)==p['metadata_v2_stop']['original_runner_sha256']
diff=''.join(difflib.unified_diff(previous.read_text().splitlines(True),runner.read_text().splitlines(True),fromfile=str(previous),tofile=str(runner)));assert (L/'hol-native-table-model-proof-v3-runner.diff').read_text()==diff
BP=Path(p['controls_build_proposal']);assert sha(BP)==p['controls_build_proposal_sha256']=='b410b9a3b682a7cbf78f0e06b0ddf84d0207d31e2a7a484941d8cde15128d46c';bp=load(BP);plan=load(bp['control_plan'])
assert bp['limits']['prelaunch_free_kib']==3145728 and p['limits']['prelaunch_free_kib']==6291456 and D['control_3gib_admission_not_applied_to_proof']
A=Path(p['controls_artifact_reviewer']);assert sha(A)==p['controls_artifact_reviewer_sha256']=='8e41d99c1c799b6185198d7c38e663d64f497e5da1a6df3c6c02ddd4ae4c944f'
pre=L/'hol-native-table-model-controls-prebuild-review-v2.py';line="for path in [old['build_directory'],p['build_directory'],cp['request_directory'],cp['new_session_directory']]:assert not Path(path).exists(),path"
artifact_original='/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/hol-native-table-model-controls-artifact-review-v2.py';assert sha(artifact_original)=='79c47c047959f43210140997e1357c02d5902b173352b503b523a5892f384695'
assert Path(artifact_original).read_text()==pre.read_text().replace(line,"assert Path(p['build_directory']).is_dir()\nfor path in [old['build_directory'],cp['request_directory'],cp['new_session_directory']]:assert not Path(path).exists(),path").replace('proposed_control_only_3gib_delta_full_metadata_and_current_preservation_passed_no_compile','control_build_inputs_retrospectively_rechecked_not_theorem_execution')
artifact_expected=Path(artifact_original).read_text()
artifact_expected=artifact_expected.replace("current=T/'current-preservation.json';r=subprocess.run([sys.executable,str(PR),'--output',str(current)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=240)","CPR=L/'hol-native-parent-preservation-after-promise-failure-review-v1.py';assert sha(CPR)=='3840860da889266e7c12d345cd9ad7fc424e580d7fdde3fbe262d85e44082431'\ncurrent=T/'current-preservation.json';r=subprocess.run([sys.executable,str(CPR),'--output',str(current)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=240)").replace("assert sha(current)==pres['expected_report_sha256'];live=load(current)","assert sha(current)=='b0016da22853439b9eddb578b75db2600afc639987d3552d789d3078ab57877e';live=load(current)").replace('control_build_inputs_retrospectively_rechecked_not_theorem_execution','control_build_inputs_current_failed_boundary_rechecked_not_theorem_execution')
assert A.read_text()==artifact_expected
A=L/'hol-native-table-model-controls-endpoint-artifact-review-v1.py';assert sha(A)=='a98bcb9147e31237ba199e8f6ebb13cd5ce1e2e5d1c3de5253d5bf8e281a6127'
T=Path(tempfile.mkdtemp(prefix='conleche-table-model-proof-static-'));arfile=T/'control-input-review.json';readcmd([p['python'],str(A),'--output',str(arfile)],300);ar=load(arfile);assert ar['pinned_files']==3267 and ar['native_exact_live_idle_count']==13 and ar['terminal_historical_linux_count']==48
C=Path(p['build_receipt']);assert sha(C)==p['build_receipt_sha256']=='b01e48448f9b56e6200c3c2fe23c52dbe064c2c2c1a85bd4ecfd2896d8f4f1fb';c=load(C)
assert c['status']=='native_table_model_controls_built_not_executed'and c['proposal_sha256']==sha(BP)and c['kernel_or_session_not_executed']and c['native_live_retained']==13 and c['linux_terminal_historical']==48 and not c['linux_liveness_or_restoration_claim']
for f,h in bp['pinned_files'].items():assert p['pinned_files'][f]==h
for f,h in c['artifacts'].items():assert sha(f)==h and p['pinned_files'][f]==h
assert len(c['commands'])==len(c['new_source_outputs'])==3
for x,n in zip(c['commands'],bp['new_sources']):
 assert x['command']==n['command']and '-pp'not in x['command']and x['passed']and x['exit_code']==0 and x['remaining_group']==x['cleanup']==[]and x['guard_stop']is None and x['exception']is None
 assert x['group_rss_cap_kib']==1048576 and x['prelaunch_free_floor_kib']==3145728 and x['deadline_seconds']==30
 assert x['seconds']<=30 and x['peak_group_rss_kib']<=1048576 and x['minimum_free_kib']>=2097152 and x['minimum_free_percent']>=20 and sha(x['log'])==x['log_sha256']
S=Path(p['fresh_source_build_receipt']);assert sha(S)==p['fresh_source_build_receipt_sha256']==plan['source_build_receipt_sha256']=='8ccc513749e380db989c5b9561999b742a548964689405f24b1c62753afcdd6a';src=load(S);assert src['status']=='native_table_model_source_built_not_executed'and src['kernel_or_session_not_executed']and len(src['new_source_outputs'])==1
SP=L/'hol-native-table-model-source-build-proposal-v1.json';sp=load(SP);assert sha(SP)==src['proposal_sha256'];sourceplan=load(p['source_plan']);assert sha(p['source_plan'])==p['source_plan_sha256']
sourceitem=sp['new_sources'][0];source=Path(sourceitem['source']).read_text();assert sha(sourceitem['source'])==sourceitem['source_sha256']
assert 'hyp th<>[] || frees(concl th)<>[]'in source and 'new_axiom'not in source and 'mk_thm'not in source and 'Obj.magic'not in source
assert re.findall(r'^ "(SOURCE_[A-Z0-9_]+)",',source,re.M)==sourceplan['fresh_export_names']
assert len(re.findall(r'^let SOURCE_\w+ = prove',source,re.M))==3
old=load(p['old_checkpoint']);assert sha(p['old_checkpoint'])==p['old_checkpoint_sha256']==plan['old_checkpoint_sha256']
assert old['new_parent_identity']==p['old_parent_identity']==plan['old_parent_identity']and p['old_parent_identity']['pid']==20636 and len(old['new_baseline_units'])==434
for k in ['old_session_directory','request_directory','new_session_directory','nonce']:assert p[k]==plan[k]
assert p['load_objects']==[c['new_source_outputs'][0]['cmo'],src['new_source_outputs'][0]['cmo'],c['new_source_outputs'][1]['cmo'],c['new_source_outputs'][2]['cmo']]
assert p['expected_exports']==plan['expected_export_names']==['Source_projection_table_model.'+n for n in sourceplan['fresh_export_names']]
assert p['required_fresh_log_markers']==plan['expected_fresh_log_markers']and len(p['required_fresh_log_markers'])==3 and p['historical_fresh_log_markers']==[]and p['preserved_proof_attempts']==[]and p['future_new_parent_not_yet_created']
req=('\t'.join(p['load_objects'])+'\n').encode();assert len(req)==p['request_bytes']==632 and hashlib.sha256(req).hexdigest()==p['request_sha256']and req.count(b'\n')==1
expectedcrcs=dict(bp['expected_interface_crcs']);built={};spec=importlib.util.spec_from_file_location('reader',bp['object_reader']);reader=importlib.util.module_from_spec(spec);spec.loader.exec_module(reader)
def desc(path):
 raw=Path(path).read_bytes();return reader.unit(reader.Decoder(raw[int.from_bytes(raw[12:16],'big'):]).decode())
for row,n in zip(c['new_source_outputs'],bp['new_sources']):
 assert row['unit']==n['unit']and row['source']==n['source']and row['source_sha256']==n['source_sha256']
 for k in ['source','cmo','cmi']:assert sha(row[k])==row[k+'_sha256']
 assert sha(row['compiled_source'])==row['source_sha256']and desc(row['cmo'])==row['descriptor']and row['unit']not in expectedcrcs
 expectedcrcs[row['unit']]=row['self_crc'];built[row['unit']]=row
for row in src['new_source_outputs']:
 for k in ['source','cmo','cmi']:assert sha(row[k])==row[k+'_sha256']
 assert sha(row['compiled_source'])==row['source_sha256']and desc(row['cmo'])==row['descriptor'];built[row['unit']]=row
forbidden=set(p['uninitialized_globals_excluded_from_load_requirements']);assert forbidden==set(bp['forbidden_required_initialized_globals'])and len(forbidden)==13
available=set(old['new_baseline_units'])-forbidden;pat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M);opens={sourceitem['unit']:sourceitem['source_open_dependencies']};comparisons=0;details=[]
for f in p['load_objects']:
 path=Path(f);md=desc(path);u=md['name'];required=set(md['required_initializers']+md['relocation_get_compunits'])|set(opens.get(u,[]));assert required<=available and not(required&forbidden),(u,sorted(required-available))
 assert u not in available and u not in forbidden;imps={}
 for kind,pp in [('cmo',path),('cmi',path.with_suffix('.cmi'))]:
  text=readcmd([bp['ocamlobjinfo'],str(pp)],15);imps[kind]={n:h for h,n in pat.findall(text)}
  for n,h in imps[kind].items():assert expectedcrcs[n]==h,(u,n);comparisons+=1
 row=built[u];assert imps['cmo']==row['imports']and imps['cmo'][u]==imps['cmi'][u]==row['self_crc']and md==row['descriptor']and md['provided_compunits']==[u]
 assert not(forbidden&set(imps['cmo']))
 available.add(u);details.append(dict(unit=u,source_sha256=row['source_sha256'],cmo_sha256=sha(path),cmi_sha256=sha(path.with_suffix('.cmi')),self_crc=row['self_crc'],required_initialized_units=sorted(required)))
assert comparisons==3504 and sorted(available|forbidden)==p['expected_baseline_units']and len(p['expected_baseline_units'])==438
assert p['new_parent_uninitialized_globals_for_future_admission']==plan['future_uninitialized_globals']==list(bp['forbidden_required_initialized_globals'])+['Native_table_model_server']
audit=Path(bp['new_sources'][1]['source']).read_text();assert 'hyp th <> [] || frees (concl th) <> []'in audit and 'List.length actual <> 3'in audit and 'Native_core_audit.native_core_expected_axioms'in audit and 'Source_projection_table_model.source_projection_table_model_theorems'in audit
Q=Path(p['queue_boundary_verifier']);assert sha(Q)=='b93faa46f593149fbf96a0bb8a8e1f32ab8a234c70fd424ef205f41bfd07cd48'
Q=L/'hol-native-table-model-old-accepted-prefix-endpoint-v1.py';assert sha(Q)=='a62fd1e36d4c278f9ffa15bca498fff8c7111ac50cd5ed38ac1a251bab1ee9ea'
endpoint=json.loads(readcmd([p['python'],str(Q)],300));assert endpoint['baseline_units']==434 and endpoint['source_axioms']==3 and endpoint['idle']['new_parent']==p['old_parent_identity']and endpoint['accepted_parent_birth_log_prefix_unchanged']
pres=p['active_preservation'];assert pres==bp['active_preservation']and p['retained_parents_verifier']==pres['reviewer']
current_pres=p['current_preservation'];assert sha(current_pres['reviewer'])==current_pres['reviewer_sha256'] and sha(current_pres['plan'])==current_pres['plan_sha256']
current=T/'preservation.json';readcmd([p['python'],current_pres['reviewer'],'--output',str(current)],240);assert sha(current)==current_pres['expected_report_sha256'];live=load(current)
assert live['failed_request_boundary_sha256']==p['failure_suffix_revision']['expected_report_sha256'] and live['failed_child35793_reaped']and live['no14thparent_created']
plan_current=load(current_pres['plan']);original_pres=Path(plan_current['original_reviewer']);assert sha(original_pres)==plan_current['original_reviewer_sha256']
pres_expected=original_pres.read_text().replace(plan_current['obsolete_exact_line'],plan_current['exact_replacement']).replace("status='exact13_native_authenticated_48_terminal_historical_preservation_review_passed'","status='exact13_native_48_terminal_and_recorded_failed_promise_boundary_passed'")
pres_expected=pres_expected.replace("review_does_not_grant_compilation=True)"," review_does_not_grant_compilation=True,\n failed_request_boundary_sha256=sha(failed_output),failed_request_reviewer_sha256=sha(failed_reviewer),\n superseded_absence_replaced_only_by_exact_recorded_failure=True,failed_child35793_reaped=True,no14thparent_created=True)")
assert Path(current_pres['reviewer']).read_text()==pres_expected
assert live['native_count']==13 and live['linux_terminal_count']==48 and live['linux_live_count_claimed']==0
assert live['proof_guard_reference']==p['limits']
for path in [p['request_directory'],p['new_session_directory']]:assert Path(path).is_dir()
# Exact actual contents, queue completion and current14 identities checked by endpoint.
result=dict(status='three_fresh_table_model_proof_inputs_retrospectively_rechecked',proposal_sha256=sha(P),runner_sha256=sha(runner),reviewer_sha256=sha(__file__),pins=len(p['pinned_files']),fresh_proof_units=1,objects=4,object_details=details,ordered_expected_exports=p['expected_exports'],expected_exports=3,required_fresh_markers=3,historical_fresh_markers=0,old_baseline_units=434,prospective_baseline_units=438,request_bytes=632,self_import_crc_comparisons=comparisons,actual_control_build_receipt_sha256=sha(C),actual_source_build_receipt_sha256=sha(S),source_and_control_artifact_recheck=True,three_actual_control_exits_reaps_verified=True,controls_input_reviewer_sha256=sha(A),controls_input_report_sha256=sha(arfile),exact_old_parent=p['old_parent_identity'],old_endpoint=endpoint,current_preservation_report_sha256=sha(current),incident_sha256=pres['incident_sha256'],native_exact_live_idle_count=13,terminal_historical_linux_count=48,old61_live_claim_not_reissued=True,failed3731_suffix_authenticated=True,historical_promise_failure_created_no_parent=True,metadata_v2_stop_preserved=p['metadata_v2_stop'],direct_hyp_and_frees_audit_and_exact3axioms=True,all_runner_functions_match_after_exact_markers=True,entire_runner_diff_verified=True,complete_writer_unchanged=True,limits=p['limits'],controls_admission3gib_does_not_change_proof_admission6gib=True,proof_execution_evidence_checked_separately=True,no_compiler_initializer_fifo_signal_or_parent_mutation=True,root_review_and_explicit_proof_grant_required=True,timing=p['timing'],scope=p['scope'])
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(dict(status=result['status'],output=str(out),sha256=sha(out)),indent=2))
