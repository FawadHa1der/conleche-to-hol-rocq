"""Read-only fifth direct-TICK_GOOD promise21 proposal review. No compiler, initializer, FIFO,
signal, daemon, process mutation, or parent launch. Optional live identity readback.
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
def ref(v):
 assert sha(v['path'])==v['sha256'],v['path']
 return Path(v['path'])
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);ap.add_argument('--live-readback',action='store_true');args=ap.parse_args();out=Path(args.output);assert not out.exists()
P=L/'hol-native-promise-protocol-proof-proposal-v5.json';assert sha(P)=='d01b61386993a0085be65c96d02d561da47cefaabc4cb2889a27ad97793572d9';q=load(P)
B=ref(q['base_proposal']);assert B==L/'hol-native-promise-protocol-proof-proposal-v2.json'and sha(B)=='f97fa207e62d92ddc1c968195be3d83ebc824ffe902c23984d56ce516c953e96';old=load(B);p=load(B)
allowed={'request_directory','new_session_directory','nonce','load_objects','request_sha256','request_bytes','queue_boundary_verifier','queue_boundary_verifier_sha256','retained_parents_verifier','retained_parents_verifier_sha256'}
assert set(q['overrides'])==allowed
for k,v in q['overrides'].items():p[k]=v
for f,h in q['additional_pins'].items():
 if f in p['pinned_files']:assert p['pinned_files'][f]==h,('pin override',f)
 p['pinned_files'][f]=h
for f,h in p['pinned_files'].items():assert sha(f)==h,('changed pin',f)
assert q['limits']==p['limits']==dict(seconds=180,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
assert q['native_live_preserved']==14 and q['linux_terminal_historical']==48 and q['control_only3GiB_does_not_change_proof6GiB']and not q['guard_changes']
assert sha(old['runner'])=='edcf6c87328a519fa78063360c077d84d8bb8efc9e360ed713dd73cff8edce16'
runner=Path(q['runner']);assert sha(runner)==q['runner_sha256']=='232902b454656a263d46d55535dbd81694466df630b461e255f260203e6e8351';s=runner.read_text();prior=Path(old['runner']).read_text();ast.parse(s)
assert s[:s.index("P=L/")]==prior[:prior.index("P=L/")]
assert s[s.index("for p,h in d['pinned_files'].items():"):]==prior[prior.index("for p,h in d['pinned_files'].items():"):]
assert "assert set(q['overrides'])==allowed"in s and "if path in d['pinned_files']:assert d['pinned_files'][path]==h"in s
previous=ref(q['previous_proof_proposal']);assert sha(previous)=='d0655b22ba3daefb922302308b8aff07667022b8aee3aea32d5c10f9523e65ba';previous_q=load(previous)
previous_runner=Path(previous_q['runner']);assert sha(previous_runner)==previous_q['runner_sha256']=='69b2a14cc765807777b17c40d6e6550f6f36ece1298f3a1f4504decd2efaab35'
assert s==previous_runner.read_text().replace(previous.name,P.name)
rd=ref(q['runner_diff']);assert rd.read_text()==''.join(difflib.unified_diff(previous_runner.read_text().splitlines(True),s.splitlines(True),fromfile=str(previous_runner),tofile=str(runner)))
for f,h in previous_q['additional_pins'].items():assert p['pinned_files'][f]==h

# Everything executed after the validated additive proposal loader is byte-identical.
for k in set(old)-{'pinned_files'}-allowed:assert p[k]==old[k],k
wrapper=Path(p['queue_boundary_verifier']);assert sha(wrapper)==p['queue_boundary_verifier_sha256']=='5a21b3966b61f03d60a8cfb9215fe75dae52429f14412535cc603e494775cdb1';ast.parse(wrapper.read_text())
w=Path(old['queue_boundary_verifier']).read_text().replace('hol-native-table-model-retained-parents-review-v1.py','hol-native-parent-preservation-after-promise-failure4-review-v1.py').replace('de156e431f833804f27ad72dedb7ee3b27328de6588458ca8c68e91f4917a225','3f64dbfb8c40e6bd3214bece35b07ea4373788f8b45701a3543b5d81439ac86c').replace('e72ad505a5f71b8b09489b152ea92022a03c05d18eb852b864912ff37ef7f8fd','e2f0441c7f2af34902ac6ace8997272d0a1305b3b4d84d2a38c34a51ba22564c').replace("p['linux_terminal_historical_count']==48 and p['linux_live_claim'] is False","p['linux_terminal_count']==48 and p['linux_live_count_claimed']==0 and len(p['complete_failed_request_chain'])==4").replace("failed_promise_boundary_sha256=p['failed_promise_boundary_sha256']","failed_promise_boundaries=p['complete_failed_request_chain']")
assert wrapper.read_text()==w
assert sha(p['retained_parents_verifier'])==p['retained_parents_verifier_sha256']=='3f64dbfb8c40e6bd3214bece35b07ea4373788f8b45701a3543b5d81439ac86c'
F=ref(q['source_build_receipt']);C=ref(q['controls_build_receipt']);f=load(F);c=load(C)
assert sha(F)=='74b8c88b4c72f2cf4d433bbf97b85a5fe92838139c8211e4c639e29e1e685787'and sha(C)=='187b2ed33e6d2cded4424008c21fb5df6185d6715e62602529ac9322b1f53b6f'
cp=load(ref(q['controls_build_proposal']));cb=load(ref(cp['base_proposal']));plan=load(ref(cp['control_plan']))
review=ref(q['actual_control_artifact_reviewer']);T=Path(tempfile.mkdtemp(prefix='conleche-promise-proof-v5-static-'));art=T/'artifacts.json'
r=subprocess.run([sys.executable,str(review),'--output',str(art)],capture_output=True,text=True,timeout=120);assert r.returncode==0,(r.stdout,r.stderr)
assert sha(art)=='015e07f35c62accc1bac59087259d8d0b103ebc4ced44af661da3e77bc82f8bf';ar=load(art)
assert ar['all_three_compilers_and_helper_exits_reaped']and ar['source_compiler_and_helper_exits_reaped']and ar['expected21_conclusion_strings_equal_stage_source']and ar['auditor_imports_actual_source_crc']
assert ar['current_native_boundary']is None and ar['exact_auditor_source_byte_unchanged']and ar['old_auditor_object_not_reused']
assert q['expected_exports']==plan['expected_export_names']==p['expected_exports']and len(p['expected_exports'])==q['expected_closed_exports']==21 and q['expected_axioms']==3
assert ref(q['expected_source_conclusions']).read_bytes()==Path(f['new_source_outputs'][0]['source']).read_bytes()
for v in q['preserved_failures']:ref(v)
assert [v['sha256']for v in q['preserved_failures']]==['5990ec683166e680474b19e447996231357e0ab835d8907273b9fa0ba6ef179a','1bfe70c284f0ec322e05ea7db15ec2b067d082e70dbe7584d8910df7f1fc3048','035ed9a9037338bd917a7ffbd426554e4fd2192eb0fa17f48a73ae775b18ad9d','9d559c1aec09b3a7c346213b032d9a9ec367db7b0164b617a3f468d5f287010b']
for k in ['request_directory','new_session_directory','nonce']:assert p[k]==plan[k]and p[k]!=old[k]
assert p['old_parent_identity']==plan['selected_parent_identity']and p['old_parent_identity']['pid']==3731 and plan['selected_baseline_units']==429
actual=f['new_source_outputs']+c['new_source_outputs'];byunit={v['unit']:v for v in actual}
objects=[c['new_source_outputs'][0]['cmo'],f['new_source_outputs'][0]['cmo'],c['new_source_outputs'][1]['cmo'],c['new_source_outputs'][2]['cmo']]
assert p['load_objects']==objects and len(objects)==4
request='\t'.join(objects)+'\n';assert len(request.encode())==p['request_bytes']==668 and hashlib.sha256(request.encode()).hexdigest()==p['request_sha256']and request.count('\n')==1
oldcp=load(p['old_checkpoint']);assert sha(p['old_checkpoint'])==p['old_checkpoint_sha256']
forbidden=set(p['uninitialized_globals_excluded_from_load_requirements']);assert len(forbidden)==12 and forbidden==set(cb['forbidden_required_initialized_globals'])
available=set(oldcp['new_baseline_units'])-forbidden;assert len(oldcp['new_baseline_units'])==429
expected=dict(cb['expected_interface_crcs']);expected.update({v['unit']:v['self_crc']for v in actual})
spec=importlib.util.spec_from_file_location('reader',cb['object_reader']);reader=importlib.util.module_from_spec(spec);spec.loader.exec_module(reader)
pat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M);comparisons=0;details=[]
for file in objects:
 path=Path(file);raw=path.read_bytes();desc=reader.unit(reader.Decoder(raw[int.from_bytes(raw[12:16],'big'):]).decode());u=desc['name'];v=byunit[u];assert desc==v['descriptor']
 required=set(desc['required_initializers']+desc['relocation_get_compunits'])
 if u=='Source_actual_promise_protocol':required|={'Con_leche','Source_table_records'}
 assert u not in available and required<=available and not required&forbidden,(u,sorted(required-available))
 for kind in ['cmo','cmi']:
  path=Path(v[kind]);assert sha(path)==v[kind+'_sha256']==p['pinned_files'][str(path)]
  t=subprocess.check_output([cb['ocamlobjinfo'],str(path)],text=True,timeout=15);imports={n:h for h,n in pat.findall(t)}
  assert imports[u]==v['self_crc']and not set(imports)&forbidden
  if kind=='cmo':assert imports==v['imports']
  for name,h in imports.items():assert expected[name]==h,(u,name);comparisons+=1
 details.append(dict(unit=u,cmo_sha256=v['cmo_sha256'],cmi_sha256=v['cmi_sha256'],self_crc=v['self_crc'],required_initialized_and_quotation_units=sorted(required)));available.add(u)
assert sorted(available|forbidden)==p['expected_baseline_units']and len(p['expected_baseline_units'])==q['prospective_baseline_units']==433
assert len(p['new_parent_uninitialized_globals_for_future_admission'])==13
assert q['current_boundary_expected_report_sha256']=='e2f0441c7f2af34902ac6ace8997272d0a1305b3b4d84d2a38c34a51ba22564c'
boundary=None
if args.live_readback:
 r=subprocess.run([p['python'],str(wrapper)],capture_output=True,text=True,timeout=180);assert r.returncode==0,(r.stdout,r.stderr);boundary=json.loads(r.stdout)
 assert boundary['native_count']==14 and boundary['linux_terminal_count']==48 and boundary['baseline_units']==429 and boundary['source_axioms']==3 and boundary['selected_parent']==p['old_parent_identity']
 assert boundary['preservation_report_sha256']==q['current_boundary_expected_report_sha256']and len(boundary['failed_promise_boundaries'])==4
for directory in [p['request_directory'],p['new_session_directory']]:assert not Path(directory).exists()
repair=load(ref(q['source_instrumentation_plan']))
assert q['all21_literal_statements_same_as_attempt4']and q['only_tick_good_tactic_changed_from_attempt4']and q['other20_tactics_and21_labels_unchanged']
os=ref(repair['original_source']).read_text();ns=ref(repair['new_source']).read_text()
assert ref(repair['new_source'])==ref(q['expected_source_conclusions'])
ob=repair['old_target_block'];nb=repair['new_target_block']
assert os.count(ob)==1 and ns.count(nb)==1 and ns.replace(nb,ob)==os
assert nb.startswith('let SOURCE_PROMISE_TICK_GOOD = prove')and 'MESON'not in nb
assert ob.split('`')[1]==nb.split('`')[1]
statement_pattern=r'let (SOURCE_PROMISE_[A-Z_]+) = prove\s*\(\s*`([^`]*)`'
oldstatements=re.findall(statement_pattern,os);newstatements=re.findall(statement_pattern,ns)
assert oldstatements==newstatements and len(newstatements)==21
labels=re.findall(r'\[SOURCE PROMISE STAGE\] SOURCE_PROMISE_[A-Z_]+',ns)
assert labels==re.findall(r'\[SOURCE PROMISE STAGE\] SOURCE_PROMISE_[A-Z_]+',os)and len(labels)==21
assert labels==q['expected_stage_diagnostics']
assert ref(repair['exact_source_diff']).read_text()==''.join(difflib.unified_diff(os.splitlines(True),ns.splitlines(True),fromfile=str(ref(repair['original_source'])),tofile=str(ref(repair['new_source']))))
assert q['expected_stage_diagnostics']==['[SOURCE PROMISE STAGE] '+name.split('.')[-1]for name in q['expected_exports']]
result=dict(expected_stage_diagnostics=q['expected_stage_diagnostics'],status='fifth_direct_tick_good_promise21_proof_static_review_passed_no_request',proposal_sha256=sha(P),reviewer_sha256=sha(__file__),runner_sha256=sha(runner),pins=len(p['pinned_files']),actual_artifact_review_sha256=sha(art),source_build_receipt_sha256=sha(F),control_build_receipt_sha256=sha(C),exact_corrected21_conclusions_checked_by_auditor=True,all21_literal_statement_strings_same_as_attempt4=True,only_tick_good_tactic_changed=True,other20_tactics_and21_stage_labels_unchanged=True,exact_runner_and_boundary_diffs_verified=True,complete_writer_monitor_handshake_cleanup_and_guards_unchanged=True,all_compilers_and_helpers_actual_exit_reap_verified=True,control_admission_kib=3145728,proof_admission_kib=6291456,object_details=details,objects=4,fresh_proof_units=1,expected_exports=21,exact_hyp_frees_and_three_axiom_audit=True,self_import_crc_comparisons=comparisons,prospective_baseline_units=433,request_bytes=668,all_four_failed_proofs_and_artifacts_preserved=True,native14_live_linux48_historical_preservation=True,current_native_boundary=boundary,live_readback_skipped=not args.live_readback,limits=p['limits'],no_compiler_link_proof_fifo_signal_or_parent_mutation=True,scope=q['scope'])
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(dict(status=result['status'],output=str(out),sha256=sha(out)),indent=2))
