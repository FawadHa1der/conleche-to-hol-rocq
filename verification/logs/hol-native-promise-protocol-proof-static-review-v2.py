"""Read-only repaired promise21 proof proposal review. No runner, compiler,
HOL initializer, FIFO contents, signal, daemon, or parent mutation. Live optional.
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
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);ap.add_argument('--live-readback',action='store_true');a=ap.parse_args();out=Path(a.output);assert not out.exists()
P=L/'hol-native-promise-protocol-proof-proposal-v2.json';assert sha(P)=='f97fa207e62d92ddc1c968195be3d83ebc824ffe902c23984d56ce516c953e96';p=load(P)
OP=L/'hol-native-promise-protocol-proof-proposal-v1.json';assert sha(OP)=='a62ba9eb7a411fc6b19a3d72b34bbf2ab3fd280cff741c25997d26ab6da261dc';old=load(OP)
for f,h in p['pinned_files'].items():assert sha(f)==h,('changed pin',f)
for f,h in old['pinned_files'].items():assert p['pinned_files'][f]==h
assert sha(old['runner'])=='38fbaa94ac0f68dc2f4e45cfc54c3317889b8e3cf7d0949140ab99743de5095a'
expected=Path(old['runner']).read_text().replace('first21 fresh promise-protocol theorem executions','repaired21 fresh promise-protocol theorem executions').replace(OP.name,P.name).replace("boundary['native_count']==13","boundary['native_count']==14").replace('native13_preserved=True','native14_preserved=True')
runner=Path(p['runner']);assert runner.read_text()==expected and sha(runner)==p['runner_sha256']=='edcf6c87328a519fa78063360c077d84d8bb8efc9e360ed713dd73cff8edce16';ast.parse(expected)
assert sha(p['runner_template'])==p['runner_template_sha256']==sha(old['runner'])
diff=''.join(difflib.unified_diff(Path(old['runner']).read_text().splitlines(True),expected.splitlines(True),fromfile=old['runner'],tofile=str(runner)))
assert Path(p['runner_diff']).read_text()==diff and sha(p['runner_diff'])==p['runner_diff_sha256']=='6e3023a7455790714016886c8e87f3faaf6ee69bb45bf62895ccf4fc59d5f686'
# Exact comparison covers all monitor, complete-write, handshake, guard, cleanup,
# finally-reap/actual-exit predicates and retained-parent signal exclusions.
for k in ['limits','cleanup_boundary','complete_writer_source','complete_writer_sha256','old_idle_verifier','old_checkpoint','old_checkpoint_sha256','old_parent_identity','old_session_directory','uninitialized_globals_excluded_from_load_requirements','new_parent_uninitialized_globals_for_future_admission','expected_baseline_units','expected_exports','required_fresh_log_markers','historical_fresh_log_markers','forbidden_markers']:assert p[k]==old[k],k
assert p['limits']==dict(seconds=180,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
assert p['native_live_preservation']==14 and p['linux_terminal_historical']==48 and p['controls_admission3GiB_does_not_change_proof_admission6GiB']
assert p['source_statements_and_proof_bodies_unchanged']and not p['source_and_control_bytes_unchanged']
assert p['actual_proof_units']==1 and p['helper_units']==0 and p['closed_exports_expected']==21
B=Path(p['controls_build_proposal']);assert sha(B)==p['controls_build_proposal_sha256']=='968ac7cf54a7a99dbd39dc052a634c5245d180384476097092ee73eec78784d5';b=load(B);plan=load(b['control_plan'])
C=Path(p['build_receipt']);assert sha(C)==p['build_receipt_sha256']=='a8d60f050d3ce39baa8920df30c26e548837d88db7e05724c7631e3e1d05676e';c=load(C)
F=Path(p['fresh_source_build_receipt']);assert sha(F)==p['fresh_source_build_receipt_sha256']=='bfabb74fceea6f350db53a5f5b061a92a67d57f69eb62151b397a751eb50616a';f=load(F)
assert sha(p['control_artifact_review'])==p['control_artifact_review_sha256']=='57ac48a1cf9a851b81d8b9962799f586ff54d79e0622824c838250e80772bcb1'
T=Path(tempfile.mkdtemp(prefix='conleche-promise-proof-v2-artifact-review-'));art=T/'actual.json'
r=subprocess.run([sys.executable,p['control_artifact_review'],'--output',str(art)],capture_output=True,text=True,timeout=120)
assert r.returncode==0,(r.stdout,r.stderr);assert sha(art)=='52b45462c7ebb786c9749471cb6f5e3448a443e2df9e333cdc417040ede18118';ar=load(art)
assert ar['all_three_compilers_and_helper_exited_reaped']and ar['all21_statements_and_proof_bodies_unchanged']
assert ar['source_crc']=='1cb7087e311210fd9cf8ec4c43bc6006'and ar['current14_live_readback']is None
for v in p['preserved_proof_attempts']:assert sha(v['path'])==v['sha256']
assert [v['sha256']for v in p['preserved_proof_attempts']]==['6351d23fda1f73b5b953e55fecba95e7b999752a0323fae36574a09927ba0bcc','5990ec683166e680474b19e447996231357e0ab835d8907273b9fa0ba6ef179a','67a0ceb3fa72443d9815db1662e0582e6a80b555b5c165a0a005386066b56dfb']
for k in ['request_directory','new_session_directory','nonce']:assert p[k]==plan[k]and p[k]!=old[k]
for k in ['old_parent_identity','old_session_directory','old_checkpoint','old_checkpoint_sha256']:assert p[k]==plan[k]
assert p['old_parent_identity']['pid']==3731 and plan['old_baseline_units']==429
actual=f['new_source_outputs']+c['new_source_outputs'];byunit={v['unit']:v for v in actual}
objects=[c['new_source_outputs'][0]['cmo'],f['new_source_outputs'][0]['cmo'],c['new_source_outputs'][1]['cmo'],c['new_source_outputs'][2]['cmo']]
assert p['load_objects']==objects and len(objects)==4
request='\t'.join(objects)+'\n';assert len(request.encode())==p['request_bytes']==668 and hashlib.sha256(request.encode()).hexdigest()==p['request_sha256']and request.count('\n')==1
oldcp=load(p['old_checkpoint']);assert sha(p['old_checkpoint'])==p['old_checkpoint_sha256']
forbidden=set(p['uninitialized_globals_excluded_from_load_requirements']);assert len(forbidden)==12 and forbidden==set(b['forbidden_required_initialized_globals'])
available=set(oldcp['new_baseline_units'])-forbidden;assert len(oldcp['new_baseline_units'])==429
expected=dict(b['expected_interface_crcs']);expected.update({v['unit']:v['self_crc']for v in c['new_source_outputs']})
spec=importlib.util.spec_from_file_location('reader',b['object_reader']);reader=importlib.util.module_from_spec(spec);spec.loader.exec_module(reader)
pat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M);comparisons=0;details=[]
for file in objects:
 path=Path(file);raw=path.read_bytes();desc=reader.unit(reader.Decoder(raw[int.from_bytes(raw[12:16],'big'):]).decode());u=desc['name'];v=byunit[u];assert desc==v['descriptor']
 required=set(desc['required_initializers']+desc['relocation_get_compunits'])
 if u=='Source_actual_promise_protocol':required|={'Con_leche','Source_table_records'}
 assert u not in available and required<=available and not required&forbidden,(u,sorted(required-available))
 for kind in ['cmo','cmi']:
  path=Path(v[kind]);assert sha(path)==v[kind+'_sha256']==p['pinned_files'][str(path)]
  t=subprocess.check_output([b['ocamlobjinfo'],str(path)],text=True,timeout=15);imports={n:h for h,n in pat.findall(t)}
  assert imports[u]==v['self_crc']and not set(imports)&forbidden
  if kind=='cmo':assert imports==v['imports']
  for name,h in imports.items():assert expected[name]==h,(u,name);comparisons+=1
 details.append(dict(unit=u,cmo_sha256=v['cmo_sha256'],cmi_sha256=v['cmi_sha256'],self_crc=v['self_crc'],required_initialized_and_quotation_units=sorted(required)));available.add(u)
assert sorted(available|forbidden)==p['expected_baseline_units']and len(p['expected_baseline_units'])==433
assert p['new_parent_uninitialized_globals_for_future_admission']==plan['future_uninitialized_globals']and len(plan['future_uninitialized_globals'])==13
wrapper=Path(p['queue_boundary_verifier']);assert sha(wrapper)==p['queue_boundary_verifier_sha256']=='271f431fe54d4105623ea8b1adad57ef4fe2be5642b3af9be57975525a962799';ast.parse(wrapper.read_text())
original=Path(old['queue_boundary_verifier']).read_text()
w=original.replace('current13-native/48-terminal','current14-native/48-terminal').replace('hol-native-parent-preservation-after-container-exit-review-v1.py','hol-native-table-model-retained-parents-review-v1.py').replace('9cb04cc11fea2d694e93f7005897c8d97411600f62a25844f8c8eeeecd7be120','de156e431f833804f27ad72dedb7ee3b27328de6588458ca8c68e91f4917a225').replace("p['native_count']==13 and p['linux_terminal_count']==48 and p['native_second_identity_idle_scan_passed']","p['native_count']==14 and p['linux_terminal_historical_count']==48 and p['linux_live_claim'] is False").replace("p=json.loads(out.read_text());","assert sha(out)=='e72ad505a5f71b8b09489b152ea92022a03c05d18eb852b864912ff37ef7f8fd'\np=json.loads(out.read_text());").replace('and13_live48_terminal_verified','and14_live48_terminal_verified').replace('native_count=13,linux_terminal_count=48','native_count=14,linux_terminal_count=48').replace(' no_compiler_proof_fifo_signal_or_restoration=True)'," failed_promise_boundary_sha256=p['failed_promise_boundary_sha256'],\n no_compiler_proof_fifo_signal_or_restoration=True)")
assert wrapper.read_text()==w
assert p['retained_parents_verifier']==b['active_preservation']['reviewer']and sha(p['retained_parents_verifier'])==p['retained_parents_verifier_sha256']=='de156e431f833804f27ad72dedb7ee3b27328de6588458ca8c68e91f4917a225'
assert sha(p['preservation_revision'])==p['preservation_revision_sha256']=='327df85c3bfae9b1234dc1bbf922b5b18835b1c965a42cffe922b2eeb395b63f'
boundary=None
if a.live_readback:
 r=subprocess.run([p['python'],str(wrapper)],capture_output=True,text=True,timeout=180);assert r.returncode==0,(r.stdout,r.stderr);boundary=json.loads(r.stdout)
 assert boundary['native_count']==14 and boundary['linux_terminal_count']==48 and boundary['baseline_units']==429 and boundary['source_axioms']==3 and boundary['selected_parent']==p['old_parent_identity']
 assert boundary['preservation_report_sha256']==p['current14_boundary_expected_report_sha256']=='e72ad505a5f71b8b09489b152ea92022a03c05d18eb852b864912ff37ef7f8fd'
 assert boundary['failed_promise_boundary_sha256']=='67a0ceb3fa72443d9815db1662e0582e6a80b555b5c165a0a005386066b56dfb'
for directory in [p['request_directory'],p['new_session_directory']]:assert not Path(directory).exists()
result=dict(status='repaired_promise21_proof_static_review_passed_no_request',proposal_sha256=sha(P),reviewer_sha256=sha(__file__),runner_sha256=sha(runner),pins=len(p['pinned_files']),actual_source_and_control_review_sha256=sha(art),source_build_receipt_sha256=sha(F),control_build_receipt_sha256=sha(C),all21_statements_and_proof_bodies_preserved=True,exact_runner_and_boundary_diffs_verified=True,complete_writer_monitor_handshake_cleanup_and_guards_unchanged=True,three_controls_actual_exit_reap_verified=True,control_admission_kib=3145728,proof_admission_kib=6291456,object_details=details,objects=4,fresh_proof_units=1,helper_units=0,expected_exports=21,exact_hyp_frees_and_three_axiom_audit=True,self_import_crc_comparisons=comparisons,prospective_baseline_units=433,request_bytes=668,source_semantic_premises_unchanged=True,original_failed_proof_and_all_artifacts_preserved=True,failed3731_boundary_explicit=True,native14_live_and_linux48_historical_preservation=True,current_native_boundary=boundary,live_readback_skipped=not a.live_readback,limits=p['limits'],no_compiler_link_proof_fifo_signal_or_parent_mutation=True,readiness='Separately reviewable proposal only; fresh original6GiB proof admission and root sole-slot grant remain mandatory.',scope=p['scope'])
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(dict(status=result['status'],output=str(out),sha256=sha(out)),indent=2))
