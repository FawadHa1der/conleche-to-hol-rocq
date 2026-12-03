from pathlib import Path
import ast, contextlib, datetime, fcntl, hashlib, io, json, runpy, subprocess, sys
W=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight');L=W/'port/verification/logs'
def sha(p):
 with Path(p).open('rb') as f:
  fcntl.fcntl(f.fileno(),48,1);return hashlib.file_digest(f,'sha256').hexdigest()
def pin(p):return dict(path=str(p),sha256=sha(p))
H=L/'hol-native-dynamic-restore-stage2-proof-controls-build-v4.py'
P=L/'hol-native-dynamic-restore-stage2-proof-controls-build-proposal-v4.json'
I=L/'hol-native-dynamic-restore-stage2-proof-controls-small-profile-independent-review-v4.json'
assert sha(H)=='08caa65bd8a639beaeb0b5d5b864177e748d2a76864f53bd11e69a3bb313aa28'
assert sha(P)=='08e1dbd45dd97b83e3210d2d5b3d496ec54423087a94b76954ed45fe5ec46b82'
assert sha(I)=='f5afbae82a096b2ac852f0707953593ceda4de3f45d94595f61acf2a769da447'
d=json.loads(P.read_text());old=json.loads((L/'hol-native-dynamic-restore-stage2-proof-controls-build-proposal-v3.json').read_text())
assert not Path(d['build_directory']).exists()
assert d['limits']==dict(seconds_per_command=30,group_rss_kib=131072,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=2228224)
for k in ['proof_limits','selected_interfaces','expected_interface_crcs','compile_environment','forbidden_required_initialized_globals','accepted_baseline']:
 assert d[k]==old[k],k
for path,h in old['pinned_files'].items():assert d['pinned_files'][path]==h
for a,b in zip(d['new_sources'],old['new_sources']):
 assert a['source']==b['source'] and a['source_sha256']==b['source_sha256'] and a['available_globals']==b['available_globals']
 assert a['command']==[x.replace(old['build_directory'],d['build_directory']) for x in b['command']]
 assert '-pp' not in a['command'] and '-ppx' not in a['command']
def tree(path):
 t=ast.parse(path.read_text());t.body=[n for n in t.body if not (isinstance(n,ast.Expr) and isinstance(n.value,ast.Constant) and isinstance(n.value.value,str))];return t
class Change(ast.NodeTransformer):
 def __init__(self):self.cap=0;self.start=0
 def visit_Constant(self,n):
  if n.value==1048576:n.value=131072;self.cap+=1
  elif n.value==3145728:n.value=2228224;self.start+=1
  elif n.value=='hol-native-dynamic-restore-stage2-proof-controls-build-proposal-v3.json':n.value='hol-native-dynamic-restore-stage2-proof-controls-build-proposal-v4.json'
  return n
t=tree(L/'hol-native-dynamic-restore-stage2-proof-controls-build-v3.py');change=Change();change.visit(t)
assert (change.cap,change.start)==(3,5)
assert ast.dump(t,include_attributes=False)==ast.dump(tree(H),include_attributes=False)
original={n:getattr(subprocess,n) for n in ['Popen','run','check_call','check_output','call']};argv=sys.argv;calls=[]
def blocked(*a,**k):calls.append((a,k));raise RuntimeError('unexpected process access')
try:
 for n in original:setattr(subprocess,n,blocked)
 sys.argv=[str(H),'--proposal-sha256',sha(P)]
 with contextlib.redirect_stdout(io.StringIO()) as out:
  try:runpy.run_path(str(H),run_name='__main__')
  except SystemExit as e:assert e.code==0
 assert json.loads(out.getvalue())['status']=='verified_pins_no_process_or_compile_or_proof' and not calls
finally:
 sys.argv=argv
 for n,v in original.items():setattr(subprocess,n,v)
o=dict(status='passed_root_exact_scoped_controller_profile_launch_review',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
 helper=pin(H),proposal=pin(P),independent_implementation_review=pin(I),
 all10573_pins_rehashed_without_process_access=True,
 entire_executable_AST_exact_approved_constant_and_proposal_name_transform=True,
 cap_constants_changed=3,startup_constants_changed=5,
 limits=d['limits'],unchanged_proof_limits=d['proof_limits'],
 exact688_interfaces_source_bytes_CRCs_runtime_globals_retained=True,
 no_partial_output_reuse=True,actual_compilation=False,HOL_proof_executed=False,full_port_complete=False)
O=L/'hol-native-dynamic-restore-stage2-proof-controls-small-profile-root-launch-review-v4.json'
with O.open('x') as f:json.dump(o,f,indent=2);f.write('\n')
O.chmod(0o444);print(json.dumps(pin(O)))
