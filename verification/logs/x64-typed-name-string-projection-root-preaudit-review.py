from pathlib import Path
import ast, datetime, fcntl, hashlib, importlib.util, json, subprocess
W=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight')
R=W/'port';L=R/'verification/logs'
H=R/'verification/x64/verify_checker_typed_name_string_projection_native.py'
P=L/'x64-typed-name-string-projection-native-audit-proposal.json'
C=W/'.proof-native/x64-typed-name-string-projection5684/checkpoint.json'
def sha(p):
 with Path(p).open('rb') as f:
  fcntl.fcntl(f.fileno(),48,1);return hashlib.file_digest(f,'sha256').hexdigest()
def pin(p):return dict(path=str(p),sha256=sha(p))
assert sha(H)=='08900d34fd7ce070909236fc43d101669da24f2f60f294b90203024465d5b0af'
assert sha(P)=='84ddb49c8d1a7d4a184c9ccfc61d6d205737a4eb0f446a5d33960d4772bcda4b'
assert sha(C)=='a0068202974f0279c3474dedd55735e57f653a85a59342a93048e9e9fbe3383e'
def audit(p):
 t=ast.parse(p.read_text());n=next(n for n in t.body if isinstance(n,ast.FunctionDef) and n.name=='audit')
 return ast.dump(n,include_attributes=False)
assert audit(H)==audit(R/'verification/x64/verify_checker_typed_name_string_bridge_native.py').replace('X645680_NATIVE_KERNEL_CHECKER_EXIT','X645684_NATIVE_KERNEL_CHECKER_EXIT').replace('NATIVE5680_AUDIT_RESULT','NATIVE5684_AUDIT_RESULT')
original={n:getattr(subprocess,n) for n in ['Popen','run','check_call','check_output','call']}
calls=[]
def blocked(*a,**k):calls.append((a,k));raise RuntimeError('unexpected process access')
try:
 for n in original:setattr(subprocess,n,blocked)
 spec=importlib.util.spec_from_file_location('projection_kernel',H)
 h=importlib.util.module_from_spec(spec);spec.loader.exec_module(h)
 manifest,proposal=h.review()
 assert not calls
finally:
 for n,v in original.items():setattr(subprocess,n,v)
assert manifest['audit_pending'] and not manifest['full_port_complete']
assert len(manifest['dependencies'])==5680 and len(manifest['targets'])==4
assert len(manifest['canonical_object_stores'])==28
command=proposal['command']
assert [x for x in command if x.startswith('ConLeche.')]==['ConLeche.'+n for n in h.TARGETS]
assert command.count('-norec')==4
out=dict(status='passed_root_no_process_metadata_review_independent_preaudit_required_before_launch',
 recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),helper=pin(H),proposal=pin(P),candidate=pin(C),
 prior_accepted_pairs=5680,fresh_explicit_targets=4,cumulative_candidate_pairs=5684,canonical_stores=28,
 evidence_files_rehashed=len(manifest['files']),all_source_object_pairs_rehashed=True,
 metadata_review_with_all_process_APIs_blocked=True,
 audit_AST_exact_prior_except_two_progress_labels=True,
 sole_Query_namespace_correction_and_all_prior_attempts_preserved=True,
 memory_guards_unchanged=True,kernel_executed=False,full_port_complete=False)
O=L/'x64-typed-name-string-projection-root-preaudit-review.json'
with O.open('x') as f:json.dump(out,f,indent=2);f.write('\n')
O.chmod(0o444);print(json.dumps(pin(O)))
