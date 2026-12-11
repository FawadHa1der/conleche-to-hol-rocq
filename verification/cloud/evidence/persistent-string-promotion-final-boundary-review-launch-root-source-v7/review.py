"""Root exact direct source adaptation review; no capsule or confirmation run."""
import ast,datetime,hashlib,json,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';P='persistent-string-promotion-'
H=E/(P+'final-boundary-review-root-launch-source-v7');O=E/(P+'final-boundary-review-root-launch-v7');checked={}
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
gp=H/'adapt.py';generator=raw(gp,'35d893b777421c03ac86171ec14a2c84cd0a4b63ed8ce2aebaba57e886cc2134')
ns={'__name__':'root_inert_boundary_companion_adapter','__file__':str(gp)};exec(compile(generator,str(gp),'exec'),ns)
generation=doc(H/'source-generation.json');params=doc(generation['parameters']['path'],generation['parameters']['sha256']);ns['validate_parameters'](params)
assert params['descriptors']['boundary_source_root_review']['sha256']=='bf893f0cba4bb9c543a09aad1a6bd65b81c3b385f11bbb86108f6da974a2aeb6'
for r in params['descriptors'].values():raw(r['path'],r['sha256'])
for name,h in ns['BASELINES'].items():
 base=raw(ns['OLD']/name,h);expected,report=ns['transform'](name,base,params)
 candidate=H/name.replace('.py','.candidate.py');actual=raw(candidate,generation['files'][str(candidate)])
 assert expected==actual and raw(O/name)==actual
 reportp=H/name.replace('.py','.conservation.json');assert doc(reportp,generation['files'][str(reportp)])==report
 def defs(b):
  s=b.decode();return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
 assert defs(base)==defs(actual)and len(defs(actual))==(6 if name=='issue-capsule.py'else 5)
 assert report['string_literal_count']==(32 if name=='issue-capsule.py'else 7)
 assert report['count_literal_changes']==(1 if name=='issue-capsule.py'else 0)
issuer=raw(O/'issue-capsule.py').decode()
assert 'len(pins)+2<=16384'in issuer and 'total<2*2**30'in issuer and 's.st_size<=256*2**20'in issuer and 'len(children)<=32'in issuer
assert "for path,digest in v['checked_files'].items():add(path,digest)"in issuer
assert not(C/(P+'final-boundary-review-root-capsule-v7.json')).exists()and not(E/(P+'final-boundary-review-v7')).exists()
raw(Path(__file__).resolve())
record={'schema':'persistent_string_promotion_final_boundary_review_launch_root_source_review_v7','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_review_passed':True,'blocking_findings':[],'independent_source_review':ref(pp),'checked_files':dict(sorted(checked.items())),'issuer_source':ref(O/'issue-capsule.py'),'confirmer_source':ref(O/'confirm-boundary.py'),'exact_generator_reconstruction_and_candidate_copy_identity_verified':True,'all_six_issuer_and_five_confirmer_definitions_byte_identical':True,'exact_32_and_7_string_literals_and_one_count_literal_only':True,'full_checked_map_union_and_two_reserved_slots_preserved':True,'actual_capsule_or_request_issued':False,'actual_boundary_confirmation_executed':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
out=C/(P+'final-boundary-review-launch-root-source-review-v7.json');b=(json.dumps(record,sort_keys=True,indent=2)+'\n').encode();out.open('xb').write(b)
print(json.dumps({'root_review':str(out),'sha256':hashlib.sha256(b).hexdigest(),'checked_files':len(checked),'issuer':record['issuer_source'],'confirmer':record['confirmer_source'],'full_port_complete':False}))
