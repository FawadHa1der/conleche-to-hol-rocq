"""Root finite source review of concrete absence V7 launcher and confirmer."""
import ast,datetime,hashlib,json,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';P='persistent-string-promotion-'
O=E/(P+'final-absence-root-launch-v7');H=E/(P+'final-absence-source-setup-v7');checked={}
def read(p,h=None):
 p=Path(p);s=p.lstat();assert p.is_relative_to(C)and p.resolve()==p and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*2**20
 b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or d==h,p
 a=p.lstat();assert all(getattr(s,k)==getattr(a,k)for k in ('st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'))
 assert str(p)not in checked or checked[str(p)]==d;checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(read(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
assert len(sys.argv)==3;peerpath=Path(sys.argv[1]);peer=doc(peerpath,sys.argv[2])
assert peer['source_review_passed']is True and peer['blocking_findings']==[]and peer['proof_acceptance']is peer['full_port_complete']is False
for p,h in peer['checked_files'].items():read(p,h)
gp=H/'build-launch-source.py';assert str(gp)in checked;generator=read(gp,checked[str(gp)])
ns={'__name__':'root_inert_absence_generator','__file__':str(gp)};exec(compile(generator,str(gp),'exec'),ns)
params=doc(H/'concrete-source-v1/parameters.json','7bd01d487d798e8e4fb5b4ed78d833dba2ebded0acc5a030240f273721216c87')
assert params=={'root_source_review_sha256':'898cc35d82679aaffcc5a79a75dbc7ce1c89eb5143f41a9f50362ed14689fc3a','actual_capture_acceptance_sha256':'a2634904ebae164578a9bda4dcc2e1233d8fae5b1c33dc98ade8ba56fdcc5db1','prepared_result_sha256':'17c55c7691eb3e40f272f3ddd073c0bb3cecabbc3250f527e3c1d10c7a74dc09'}
generation=doc(O/'source-generation.json');assert generation['parameters']==ref(H/'concrete-source-v1/parameters.json')
for name,h in ns['BASELINES'].items():
 old=read(ns['OLD']/name,h);expected,conserved=ns['render'](name,old,params);actual=read(O/name,generation['sources'][name]['sha256']);assert actual==expected and generation['conservation'][name]==conserved
 def defs(b):
  s=b.decode();return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
 assert defs(old)==defs(actual)and len(defs(actual))==(2 if name=='issue-request.py'else 4)
assert checked[str(O/'issue-request.py')]=='ff9efb625331a157ea05317a10a0efc0cdf9b4e18da7c9309fb9dc69e2a522b0'
assert checked[str(O/'confirm-scan.py')]=='0ae046ce309591f2f8f0f326fbcaa62cac7c8a7c9d08358f6bdbff13120a0e6a'
collector=doc(C/(P+'final-absence-root-source-review-v6.json'),params['root_source_review_sha256']);assert collector['source_review_passed']is True and collector['blocking_findings']==[]
acceptedpath=C/(P+'boundary-preparation-root-actual-acceptance-v7.json');accepted=doc(acceptedpath,params['actual_capture_acceptance_sha256'])
assert accepted['actual_full_preparation_accepted']is True and accepted['actual_tool_terminal_collected']is True and accepted['actual_tool_terminal_exit_code']==0
assert accepted['proof_acceptance']is accepted['full_port_complete']is False
pp=E/(P+'boundary-bindings-v7/preparation-result.json');prepared=doc(pp,params['prepared_result_sha256']);assert accepted['preparation_result']==ref(pp)
assert prepared['post_disposition_sessions']==[20696,35992,42707,46293,46479,64642,70628,72360,73700,87689]and len(prepared['leaders'])==585 and len(prepared['required_absent_pids'])==59
assert len(prepared['history']['jobs'])==11 and prepared['history']['jobs'][3]['session_id']is None
assert not(C/(P+'final-absence-root-disposition-v7.json')).exists()and not(E/(P+'final-absence-v7')).exists()
read(Path(__file__).resolve())
record={'schema':'persistent_string_promotion_final_absence_launch_root_source_review_v7','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checked_files':dict(sorted(checked.items())),'independent_review':ref(peerpath),'issue_source':ref(O/'issue-request.py'),'confirm_source':ref(O/'confirm-scan.py'),'all_six_helper_definitions_byte_identical':True,'exact_frozen_predecessor_derivation_verified':True,'actual_capture_acceptance':ref(acceptedpath),'source_review_passed':True,'blocking_findings':[],'actual_scan_or_activation':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
out=C/(P+'final-absence-launch-root-source-review-v7.json');b=(json.dumps(record,sort_keys=True,indent=2)+'\n').encode();out.open('xb').write(b)
print(json.dumps({'root_review':ref(out)if str(out)in checked else {'path':str(out),'sha256':hashlib.sha256(b).hexdigest()},'checked_files':len(checked),'source_review_passed':True,'full_port_complete':False}))
