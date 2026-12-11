"""Root concrete boundary helper conservation and exact journal-bound exception review."""
import ast,datetime,hashlib,json,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';P='persistent-string-promotion-';H=E/(P+'final-boundary-review-root-launch-source-v8');O=E/(P+'final-boundary-review-root-launch-v8');checked={}
def raw(p,h=None):
 p=Path(p);s=p.lstat();cap=32*2**20 if p==E/(P+'boundary-preparation-v9/input-inventory.json') else 16*2**20
 assert p.is_relative_to(C) and p.resolve()==p and stat.S_ISREG(s.st_mode) and s.st_nlink==1 and s.st_size<=cap,p
 b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or d==h,p
 a=p.lstat();assert all(getattr(s,k)==getattr(a,k) for k in ('st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'))
 assert str(p) not in checked or checked[str(p)]==d;checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(raw(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def records(d):
 for p,h in d.items():raw(p,h['sha256'] if isinstance(h,dict) else h)
def defs(b):
 t=b.decode();return {n.name:ast.get_source_segment(t,n) for n in ast.parse(t).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
assert len(sys.argv)==5
pp=Path(sys.argv[1]);peer=doc(pp,sys.argv[2]);assert peer['source_review_passed'] is True and peer['blocking_findings']==[] and peer['proof_acceptance'] is peer['full_port_complete'] is False
records(peer['checked_files'])
params=doc(Path(sys.argv[3]),sys.argv[4]);gp=H/'adapt.py';g=raw(gp,'7c70eb6ff53e066d4881dcd8f2684ec146f29ebeb72e6faa39375c18f4b6d9ba');ns={'__name__':'root_inert_companions','__file__':str(gp)};exec(compile(g,str(gp),'exec'),ns)
ns['validate_parameters'](params)
for v in params['descriptors'].values():raw(v['path'],v['sha256'])
for name,h in ns['BASELINES'].items():
 old=raw(ns['OLD']/name,h);base,report=ns['transform'](name,old,params);candidate=raw(H/name.replace('.py','.candidate.py'));assert candidate==base
 new=raw(O/name)
 if name=='issue-capsule.py':assert new==base and defs(old)==defs(new) and len(defs(new))==6
 else:
  oldcmp=b'assert p.stat().st_size<=64*2**20';newcmp=b"assert p.stat().st_size<=(128*2**20 if p == A/'physical-capture.json' else 64*2**20)"
  assert base.count(oldcmp)==1 and new==base.replace(oldcmp,newcmp)
  d0,d1=defs(base),defs(new);assert d0.keys()==d1.keys() and len(d1)==5 and {k for k in d0 if d0[k]!=d1[k]}=={'raw'}
  assert d1['raw']==d0['raw'].replace(oldcmp.decode(),newcmp.decode())
  # The one exception is a fixed output path; all other paths keep64MiB.
  for path,size,accept in [(O/'x',64*2**20,True),(O/'x',64*2**20+1,False),(E/(P+'final-boundary-review-v8/physical-capture.json'),128*2**20,True),(E/(P+'final-boundary-review-v8/physical-capture.json'),128*2**20+1,False),(E/(P+'final-boundary-review-v7/physical-capture.json'),64*2**20+1,False)]:
   assert (size<=(128*2**20 if path==E/(P+'final-boundary-review-v8/physical-capture.json') else 64*2**20))==accept
rootref=params['descriptors']['boundary_source_root_review'];root=doc(rootref['path'],rootref['sha256']);assert root['source_review_passed'] is True and root['blocking_findings']==[] and root['exact_proposed_final_record_passes_unchanged_source_clearance'] is True
records(root['exact_runtime_required_implementation_pins']);assert len(root['exact_runtime_required_implementation_pins'])==15
raw(Path(__file__).resolve())
record={'schema':'persistent_string_promotion_final_boundary_root_companions_root_source_review_v8','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checked_files':dict(sorted(checked.items())),'independent_source_review':ref(pp),'source_review_passed':True,'blocking_findings':[],'exact16_issuer_path_hash_literal_retarget_verified':True,'issuer_all6_definitions_byte_identical':True,'confirmer_all_other4_definitions_byte_identical':True,'confirmer_only_raw_exact_current_physical_journal_bound_changed':True,'physical_journal_maximum_bytes':128*2**20,'all_other_metadata_maximum_bytes':64*2**20,'proof_and_payload_resource_limits_unchanged':True,'actual_capsule_or_confirmation_executed':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
out=C/(P+'final-boundary-root-companions-root-source-review-v8.json');b=(json.dumps(record,sort_keys=True,indent=2)+'\n').encode();out.open('xb').write(b);print(json.dumps({'review':str(out),'sha256':hashlib.sha256(b).hexdigest(),'checked_files':len(checked),'full_port_complete':False}))
