"""Read-only additive table proof-v2 and authenticated failed-request suffix review.
Runs only metadata/object/process inspections, never a runner/compiler/FIFO.
"""
from pathlib import Path
import argparse,ast,hashlib,json,subprocess,tempfile,difflib
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def load(p):return json.loads(Path(p).read_text())
def checked(e):assert sha(e['path'])==e['sha256'];return Path(e['path'])
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);a=ap.parse_args();out=Path(a.output);assert not out.exists()
P=L/'hol-native-table-model-proof-proposal-v2.json';assert sha(P)=='74ade31a29158c3551b952c8d213ab16f51c36117c3d1a3d5c74f7e3534dcb8a';p=load(P)
D=p['additive_derivation'];OP=checked(D['original_proposal']);old=load(OP);OB=checked(D['original_runner']);V1=checked(D['original_full_static_reviewer']);R1=checked(D['original_full_static_report'])
for f,h in old['pinned_files'].items():assert p['pinned_files'][f]==h
for f,h in p['pinned_files'].items():assert sha(f)==h,('changed pin',f)
assert set(p)-set(old)=={'failure_suffix_revision','additive_derivation'}
for k,v in old.items():
 if k not in {'runner','runner_sha256','pinned_files','delta'}:assert p[k]==v,('unexpected old field delta',k)
assert p['limits']==dict(seconds=180,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
assert p['request_bytes']==632 and len(p['load_objects'])==4 and len(p['expected_exports'])==3 and len(p['expected_baseline_units'])==438
block="# Additive current boundary: the separately reviewed failed promise request on3731.\n# Original13 preservation alone does not authenticate this appended chronological suffix.\nfailed_boundary=d['failure_suffix_revision']\nfailed_boundary_output=preservation_dir/'failed-promise-boundary.json'\nfailed_boundary_run=subprocess.run([d['python'],failed_boundary['reviewer'],'--output',str(failed_boundary_output)],\n    stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=240)\n(preservation_dir/'failed-promise-stdoutstderr.log').write_text(failed_boundary_run.stdout)\nprint('FAILED REQUEST BOUNDARY '+json.dumps(dict(exit_code=failed_boundary_run.returncode,\n    report=str(failed_boundary_output))),flush=True)\nassert failed_boundary_run.returncode==0,failed_boundary_run.stdout\nassert sha(failed_boundary_output)==failed_boundary['expected_report_sha256']\nfailed_boundary_readback=json.loads(failed_boundary_output.read_text())\nassert failed_boundary_readback['native_count']==13 and failed_boundary_readback['linux_terminal_count']==48\nassert failed_boundary_readback['old_parent_ready'] and failed_boundary_readback['authenticated_child_group_absent']\nassert failed_boundary_readback['child_actual_exit_code']==1 and not failed_boundary_readback['new_parent_created']\nassert failed_boundary_readback['no_partial_queue_frame'] and failed_boundary_readback['accepted_exports']==0\n"
marker="initial=host();assert initial['actual_free_kib']>=6291456 and initial['pressure_free_percent']>=20,initial"
s=OB.read_text();assert s.count(marker)==1;s=s.replace(OP.name,P.name).replace(marker,block+marker)
marker=" native_retained_before_request=13,linux_terminal_historical=48,linux_liveness_or_restoration_claim=False)";assert s.count(marker)==1
s=s.replace(marker," native_retained_before_request=13,linux_terminal_historical=48,linux_liveness_or_restoration_claim=False,\n failed_promise_boundary_readback=str(failed_boundary_output),failed_promise_boundary_sha256=sha(failed_boundary_output))")
B=Path(p['runner']);assert sha(B)==p['runner_sha256']and B.read_text()==s
func=lambda x:{n.name:ast.dump(n,include_attributes=False)for n in ast.parse(x).body if isinstance(n,ast.FunctionDef)};assert func(B.read_text())==func(OB.read_text())
assert s.index('preservation_run=subprocess.run')<s.index('failed_boundary_run=subprocess.run')<s.index('initial=host()')<s.index('Q.mkdir(')
assert (L/'hol-native-table-model-proof-v2-runner.diff').read_text()==''.join(difflib.unified_diff(OB.read_text().splitlines(True),s.splitlines(True),fromfile=str(OB),tofile=str(B)))
T=Path(tempfile.mkdtemp(prefix='conleche-table-model-proof-v2-review-'));base=T/'v1-full-metadata.json'
r=subprocess.run([p['python'],str(V1),'--output',str(base)],capture_output=True,text=True,timeout=360);(T/'v1-stdoutstderr.log').write_text(r.stdout+r.stderr);assert r.returncode==0,(r.stdout,r.stderr)
assert sha(base)==sha(R1)=='1d64ea777deacc4a308b95624a1ff7bf4f58bcfe090130e85d4a8b05328a56e0';b=load(base)
assert b['self_import_crc_comparisons']==3504 and b['pins']==3293 and b['native_exact_live_idle_count']==13 and b['terminal_historical_linux_count']==48
F=p['failure_suffix_revision'];assert sha(F['reviewer'])==F['reviewer_sha256']=='76f5fe8565e770168248c88006787fc5bacc6906a6f76a535dd62f798db41193'
assert sha(F['expected_report'])==F['expected_report_sha256']==sha(F['root_report'])==F['root_report_sha256']=='67a0ceb3fa72443d9815db1662e0582e6a80b555b5c165a0a005386066b56dfb'
assert sha(F['archive'])==F['archive_sha256']=='5990ec683166e680474b19e447996231357e0ab835d8907273b9fa0ba6ef179a'and sha(F['checkpoint'])==F['checkpoint_sha256'];archive=load(F['archive'])
for f in archive['files']:assert sha(f['path'])==f['sha256']
current=T/'failed-boundary.json';r=subprocess.run([p['python'],F['reviewer'],'--output',str(current)],capture_output=True,text=True,timeout=240);(T/'boundary-stdoutstderr.log').write_text(r.stdout+r.stderr);assert r.returncode==0,(r.stdout,r.stderr)
assert sha(current)==F['expected_report_sha256'];boundary=load(current)
assert boundary['native_count']==13 and boundary['linux_terminal_count']==48 and boundary['complete_request_bytes']==668
assert boundary['child_actual_exit_code']==1 and boundary['authenticated_child_group_absent']and boundary['old_parent_ready']and not boundary['new_parent_created']and boundary['accepted_exports']==0 and boundary['no_partial_queue_frame']
assert boundary['old_parent_identity']['pid']==3731 and p['old_parent_identity']['pid']==20636
for path in [p['request_directory'],p['new_session_directory']]:assert not Path(path).exists()
result=dict(status='additive_table_model_proof_v2_full_static_and_failed_suffix_review_passed_no_request',proposal_sha256=sha(P),runner_sha256=sha(B),reviewer_sha256=sha(__file__),original_full_review_sha256=sha(base),pinned_files=len(p['pinned_files']),all_original_pins_preserved=True,all_source_control_request_bytes_load_order_baseline_exports_and_guards_unchanged=True,all_runtime_function_ast_unchanged=True,entire_additive_runner_diff_verified=True,objects=4,prospective_exports=3,prospective_baseline=438,request_bytes=632,provider_crc_comparisons=3504,actual_controls_checkpoint_sha256=p['build_receipt_sha256'],failure_checkpoint_sha256=F['checkpoint_sha256'],failure_archive_sha256=F['archive_sha256'],failed_boundary_review_sha256=sha(current),current_native_live_idle=13,terminal_historical_linux=48,failed_child35793_reaped=True,no14thparent_created=True,exact3731_failed_suffix_authenticated=True,table20636_birth_boundary_unchanged=True,limits=p['limits'],source_and_guard_failures_preserved=True,no_compiler_proof_initializer_fifo_signal_or_parent_action=True,root_review_and_explicit_proof_grant_still_required=True)
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(dict(output=str(out),sha256=sha(out),status=result['status']),indent=2))
