import ast, contextlib, datetime, fcntl, hashlib, io, json, runpy, subprocess, sys
from pathlib import Path
R=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port')
L=R/'verification/logs'
H=R/'verification/x64/compile_typed_name_string_push_native_v1.py'
P=L/'x64-typed-name-string-push-firstcheck-plan-v1.json'
T=R/'verification/x64/compile_typed_name_string_projection_native_v2.py'
def sha(p):
 with Path(p).open('rb') as f:
  fcntl.fcntl(f.fileno(),48,1);return hashlib.file_digest(f,'sha256').hexdigest()
assert sha(H)=='705375549b5694f769b85865454dd44c97f34c6b123c17882c57143409faeed6'
assert sha(P)=='fdc3fba3d45e9ff268cb41c57da7f14df356cbd051d8e425d02c12c9c6a00764'
d=json.loads(P.read_text())
for path,h in d['evidence_pins'].items():assert sha(path)==h,path
def funcs(p):return {x.name:ast.dump(x,include_attributes=False) for x in ast.parse(p.read_text()).body if isinstance(x,ast.FunctionDef)}
f,t=funcs(H),funcs(T)
names=d['unchanged_function_ASTs']
assert len(names)==6
for n in names: assert f[n]==t[n],n
original={n:getattr(subprocess,n) for n in ['Popen','run','check_call','check_output','call']}
calls=[]
def blocked(*a,**k):calls.append((a,k));raise RuntimeError('unexpected process access')
oldargv=sys.argv
try:
 for n in original:setattr(subprocess,n,blocked)
 sys.argv=[str(H),*d['ordered_targets']]
 with contextlib.redirect_stdout(io.StringIO()) as output:
  try:runpy.run_path(str(H),run_name='__main__')
  except SystemExit as e:assert e.code==0
 report=json.loads(output.getvalue());assert report['compiler_or_host_process_access'] is False
 assert report['status']==d['status'] and calls==[]
 sys.argv=[str(H),'--compile',d['ordered_targets'][0]]
 try:runpy.run_path(str(H),run_name='__main__')
 except AssertionError as e:assert str(e).startswith('UNREADY:')
 else:raise AssertionError('unready compile was admitted')
 assert not calls
finally:
 sys.argv=oldargv
 for n,v in original.items():setattr(subprocess,n,v)
o=dict(status='passed_root_UNREADY_draft_review_no_compiler_host_or_process_access',
 recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
 helper=dict(path=str(H),sha256=sha(H)),plan=dict(path=str(P),sha256=sha(P)),
 rehashed_evidence_pins=len(d['evidence_pins']),unchanged_monitor_function_ASTs=names,
 metadata_with_process_APIs_blocked_passed=True,unready_compile_rejected_before_process_access=True,
 exact_query_namespace_correction_retained=True,
 actual_compilation=False,accepted5684_materialization_and_final_review_still_required=True,full_port_complete=False)
O=L/'x64-typed-name-string-push-firstcheck-draft-root-review-v1.json'
with O.open('x') as out:json.dump(o,out,indent=2);out.write('\n')
O.chmod(0o444);print(json.dumps({'path':str(O),'sha256':sha(O)}))
