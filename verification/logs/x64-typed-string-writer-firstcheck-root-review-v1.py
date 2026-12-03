from pathlib import Path
import ast,contextlib,datetime,fcntl,hashlib,io,json,runpy,subprocess,sys
R=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port');L=R/'verification/logs'
H=R/'verification/x64/compile_typed_string_writer_native_v1.py';P=L/'x64-typed-string-writer-firstcheck-plan-v1.json'
I=L/'x64-typed-string-writer-firstcheck-independent-review-v1.json'
def sha(p):
 with Path(p).open('rb')as f:
  fcntl.fcntl(f.fileno(),48,1);return hashlib.file_digest(f,'sha256').hexdigest()
def pin(p):return dict(path=str(p),sha256=sha(p))
assert sha(H)=='95cfa5e3f23062ca254da64dc085ea32bad1d4c0c91f34a7a481d681156e532a'
assert sha(P)=='df41a7f9c556251e1a280c48d4c299816937e64dc436ac5ea3e78d4b0b9efece'
assert sha(I)=='93c401e62d80763eeb81ddcb263c1e756ac968d9cd2a04f91cf46407da9b89b5'
d=json.loads(P.read_text())
def funcs(p):return {n.name:ast.dump(n,include_attributes=False)for n in ast.parse(p.read_text()).body if isinstance(n,ast.FunctionDef)}
a,b=funcs(H),funcs(R/'verification/x64/compile_typed_name_string_push_native_v2.py')
names=['sha','memory','preserve_prelaunch_observation','configuration','source','check']
for n in names:assert a[n]==b[n],n
for p,h in d['evidence_pins'].items():assert sha(p)==h,p
original={n:getattr(subprocess,n)for n in ['Popen','run','check_call','check_output','call']};argv=sys.argv;calls=[]
def blocked(*a,**k):calls.append((a,k));raise RuntimeError('unexpected process access')
try:
 for n in original:setattr(subprocess,n,blocked)
 sys.argv=[str(H),*d['ordered_targets']]
 with contextlib.redirect_stdout(io.StringIO())as output:
  try:runpy.run_path(str(H),run_name='__main__')
  except SystemExit as e:assert e.code==0
 report=json.loads(output.getvalue());assert report['prior_pairs']==5684 and report['prospective_cumulative_pairs']==5687
 assert report['prior_checkpoint_sha256']=='29e092855e613083e25bba4efc3be18712504b3565cddda538dd30a835b925b5'
 assert not calls
finally:
 sys.argv=argv
 for n,v in original.items():setattr(subprocess,n,v)
o=dict(status='passed_root_writer_firstcheck_review_fresh_admission_required',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
 helper=pin(H),plan=pin(P),independent_review=pin(I),all_evidence_pins_rehashed=len(d['evidence_pins']),
 six_shared_monitor_function_ASTs_unchanged=True,metadata_mode_with_all_process_APIs_blocked=True,
 prior_pairs=5684,ordered_targets=d['ordered_targets'],unchanged_guards=report['guards'],
 scope='Three writer sources can be compiled independently of unaccepted push/intern sources. Kernel acceptance and any cumulative baseline combination remain separate.',
 actual_compilation=False,full_port_complete=False)
O=L/'x64-typed-string-writer-firstcheck-root-review-v1.json'
with O.open('x')as f:json.dump(o,f,indent=2);f.write('\n')
O.chmod(0o444);print(json.dumps(pin(O)))
