from pathlib import Path
import ast, contextlib, datetime, fcntl, hashlib, io, json, runpy, subprocess, sys
R=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port');L=R/'verification/logs'
H=R/'verification/x64/compile_typed_name_string_push_native_v2.py';P=L/'x64-typed-name-string-push-firstcheck-plan-v2.json'
def sha(p):
 with Path(p).open('rb')as f:
  fcntl.fcntl(f.fileno(),48,1);return hashlib.file_digest(f,'sha256').hexdigest()
def pin(p):return dict(path=str(p),sha256=sha(p))
assert sha(H)=='5231c40458e960e4737c00594d5d6ab6c106b9fecbebf5f048a5e2e9c86580ef'
assert sha(P)=='432533dafe0202a727a255997fde38ce1a01a5e6a78f16f8d7b374893fefc588'
d=json.loads(P.read_text())
def funcs(p):return {n.name:ast.dump(n,include_attributes=False)for n in ast.parse(p.read_text()).body if isinstance(n,ast.FunctionDef)}
assert funcs(H)==funcs(R/'verification/x64/compile_typed_name_string_push_native_v1.py')
assert len(funcs(H))==8
for path,h in d['evidence_pins'].items():assert sha(path)==h,path
original={n:getattr(subprocess,n)for n in ['Popen','run','check_call','check_output','call']};argv=sys.argv;calls=[]
def blocked(*a,**k):calls.append((a,k));raise RuntimeError('unexpected process access')
try:
 for n in original:setattr(subprocess,n,blocked)
 sys.argv=[str(H),*d['ordered_targets']]
 with contextlib.redirect_stdout(io.StringIO())as out:
  try:runpy.run_path(str(H),run_name='__main__')
  except SystemExit as e:assert e.code==0
 report=json.loads(out.getvalue());assert report['prior_pairs']==5684 and report['prospective_cumulative_pairs']==5688
 assert report['prior_checkpoint_sha256']=='29e092855e613083e25bba4efc3be18712504b3565cddda538dd30a835b925b5'
 assert not calls
finally:
 sys.argv=argv
 for n,v in original.items():setattr(subprocess,n,v)
o=dict(status='passed_root_READYpush_firstcheck_review_independent_review_required_before_launch',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
 helper=pin(H),plan=pin(P),all_evidence_pins_rehashed=len(d['evidence_pins']),
 all_eight_function_ASTs_unchanged=True,metadata_mode_with_all_process_APIs_blocked=True,
 prior_pairs=5684,ordered_targets=d['ordered_targets'],expected_next_pairs=5688,
 exact_Query_namespace_and_accepted_object_reconciled=True,
 unchanged_guards=report['guards'],actual_compilation=False,full_port_complete=False)
O=L/'x64-typed-name-string-push-firstcheck-root-review-v2.json'
with O.open('x')as f:json.dump(o,f,indent=2);f.write('\n')
O.chmod(0o444);print(json.dumps(pin(O)))
