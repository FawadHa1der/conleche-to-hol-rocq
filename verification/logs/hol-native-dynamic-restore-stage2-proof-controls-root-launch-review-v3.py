from pathlib import Path
import ast, contextlib, datetime, fcntl, hashlib, io, json, runpy, subprocess, sys
W=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight')
L=W/'port/verification/logs'
def sha(p):
 with Path(p).open('rb') as f:
  fcntl.fcntl(f.fileno(),48,1);return hashlib.file_digest(f,'sha256').hexdigest()
def pin(p):return dict(path=str(p),sha256=sha(p))
P=L/'hol-native-dynamic-restore-stage2-proof-controls-build-proposal-v3.json'
H=L/'hol-native-dynamic-restore-stage2-proof-controls-build-v3.py'
assert sha(P)=='2e6564a650300c6eacb0fcb613ea25e27bfb1d8faa96b063addac7b55a39a44c'
assert sha(H)=='3a7f4d64113e86513d1d1d0250092a2a99da6b4a7043ff9402484624695fbdf0'
d=json.loads(P.read_text())
old=json.loads((L/'hol-native-dynamic-restore-stage2-proof-controls-build-proposal-v2.json').read_text())
assert d['status']=='reviewed_ready_for_controller_build'
assert d['future_selected_interface_count']==688 and len(d['selected_interfaces'])==688
assert d['selected_interfaces']==old['selected_interfaces']
assert not Path(d['build_directory']).exists()
for k in ['limits','proof_limits','compile_environment','expected_interface_crcs','forbidden_required_initialized_globals','accepted_baseline']:
 assert d[k]==old[k],k
for oldpin,h in old['pinned_files'].items(): assert d['pinned_files'][oldpin]==h
for s,t in zip(d['new_sources'],old['new_sources']):
 assert s['source']==t['source'] and s['source_sha256']==t['source_sha256']
 assert s['available_globals']==t['available_globals']
 assert s['command']==[x.replace(old['build_directory'],d['build_directory']) for x in t['command']]
def funcs(p):return {n.name:ast.dump(n,include_attributes=False) for n in ast.walk(ast.parse(p.read_text())) if isinstance(n,ast.FunctionDef)}
assert funcs(H)==funcs(L/'hol-native-dynamic-restore-stage2-proof-controls-build-v2.py')
original={n:getattr(subprocess,n) for n in ['Popen','run','check_call','check_output','call']}
oldargv=sys.argv;calls=[]
def blocked(*a,**k):calls.append((a,k));raise RuntimeError('unexpected subprocess')
try:
 for n in original:setattr(subprocess,n,blocked)
 sys.argv=[str(H),'--proposal-sha256',sha(P)]
 with contextlib.redirect_stdout(io.StringIO()) as output:
  try:runpy.run_path(str(H),run_name='__main__')
  except SystemExit as e:assert e.code==0
 report=json.loads(output.getvalue());assert report['status']=='verified_pins_no_process_or_compile_or_proof'
 assert not calls
finally:
 sys.argv=oldargv
 for n,v in original.items():setattr(subprocess,n,v)
O=L/'hol-native-dynamic-restore-stage2-proof-controls-root-launch-review-v3.json'
result=dict(status='passed_root_READY_controls_recipe_review_actual_compilation_pending',
 recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),proposal=pin(P),helper=pin(H),
 reviewed_actual33_root=d['compiled_prerequisite_root_review'],source_materialization_independent_review=d['source_independent_review'],
 pins_rehashed=len(d['pinned_files']),distinct_selected_interfaces=688,
 metadata_helper_run_with_all_process_APIs_blocked=True,all_controller_function_ASTs_unchanged=True,
 two_commands_change_only_fresh_output_directory=True,all_prior_pins_retained=True,
 source_bytes_runtime_admissions_CRCs_and_guards_unchanged=True,
 final_independent_READY_delta_review_required_before_launch=True,
 actual_compilation=False,HOL_proof_executed=False,full_port_complete=False)
with O.open('x') as f:json.dump(result,f,indent=2);f.write('\n')
O.chmod(0o444);print(json.dumps(pin(O)))
