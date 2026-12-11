"""Root source-only reconstruction of the V7 writer request issuer."""
import ast,datetime,hashlib,json,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';P='persistent-string-promotion-'
H=E/(P+'gate-materialization-root-post-source-v7');O=E/(P+'gate-materialization-root-launch-v7');checked={}
def raw(p,h=None):
 p=Path(p);s=p.lstat();assert p.is_relative_to(C)and p.resolve()==p and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*2**20
 b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or d==h,p
 a=p.lstat();assert all(getattr(s,k)==getattr(a,k)for k in ('st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'))
 assert str(p)not in checked or checked[str(p)]==d;checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(raw(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
assert len(sys.argv)==3;pp=Path(sys.argv[1]);peer=doc(pp,sys.argv[2])
assert peer['source_review_passed']is True and peer['blocking_findings']==[]and peer['proof_acceptance']is peer['full_port_complete']is False
for p,h in peer['checked_files'].items():raw(p,h)
manifest=doc(H/'concrete-issuer-v1/manifest.json','a74f25d482ea37b68d74306a7d0b78b746ecdea01af7f7561a0874f70430cee3')
for p,h in manifest['files'].items():raw(p,h)
doc(H/'concrete-issuer-v1/freeze.json','1528618a190d046842b3caba78857efa24f2284321a9026edfdacc16dab761b0')
gp=H/'revision2/build-source.py';generator=raw(gp,'0e2c67b30701911a1e1effd7aba0a4d8e702357793f1ce9f676366e8cef71afe')
ns={'__name__':'root_inert_writer_issuer_generator','__file__':str(gp)};exec(compile(generator,str(gp),'exec'),ns)
params=doc(H/'concrete-issuer-v1/parameters.json');base=raw(ns['OLD']/'issue-request.py',ns['BASELINES']['issue-request.py'])
expected,report=ns['render_issue'](params,{'issue-request.py':base});new=raw(O/'issue-request.py','75269522ce5f9bc0c446166577d6a872de998df980a3c49cd3cae28d7e0ae02f');assert expected['issue-request.py']==new
def defs(b):
 s=b.decode();return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
assert defs(base)==defs(new)and set(defs(new))=={'doc','save','ref'}
assert 'expected_count<=16382'in new.decode()
for r in params['descriptors'].values():raw(r['path'],r['sha256'])
accept=doc(params['descriptors']['preparation_acceptance']['path'],'a2634904ebae164578a9bda4dcc2e1233d8fae5b1c33dc98ade8ba56fdcc5db1')
assert accept['actual_full_preparation_accepted']is True and accept['actual_tool_terminal_exit_code']==0
writer=doc(params['descriptors']['writer_review']['path'],'77fa577f7faf91b25215a5a897f5cc7dd82e15392caf75a16920d437c177d8fa')
assert writer['source_review_passed']is True and writer['blocking_findings']==[]
for value in (accept,writer):assert value['proof_acceptance']is value['full_port_complete']is False
assert not(C/(P+'gate-materialization-root-request-v7.json')).exists()
raw(Path(__file__).resolve())
record={'schema':'persistent_string_promotion_gate_materialization_issuer_root_source_review_v7','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source':ref(O/'issue-request.py'),'checked_files':dict(sorted(checked.items())),'independent_review':ref(pp),'three_definitions_byte_identical':True,'exact_reviewed_generator_reconstruction_verified':True,'capsule_count_cap_with_two_reserved_slots':16382,'source_review_passed':True,'blocking_findings':[],'actual_writer_request_issued':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
out=C/(P+'gate-materialization-issuer-root-source-review-v7.json');b=(json.dumps(record,sort_keys=True,indent=2)+'\n').encode();out.open('xb').write(b)
print(json.dumps({'root_review':str(out),'sha256':hashlib.sha256(b).hexdigest(),'checked_files':len(checked),'full_port_complete':False}))
