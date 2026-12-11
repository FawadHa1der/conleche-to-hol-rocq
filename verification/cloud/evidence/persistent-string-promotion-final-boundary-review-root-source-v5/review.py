"""Root concrete driver V5 source review; never runs the boundary driver."""
import ast,datetime,hashlib,json,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';P='persistent-string-promotion-'
H=E/(P+'final-boundary-review-source-v5');checked={}
def raw(p,h=None):
 p=Path(p);s=p.lstat();cap=32*2**20 if p==E/(P+'boundary-preparation-v9/input-inventory.json')else 16*2**20
 assert p.is_relative_to(C)and p.resolve()==p and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=cap
 b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or d==h,p
 a=p.lstat();assert all(getattr(s,k)==getattr(a,k)for k in ('st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'))
 assert str(p)not in checked or checked[str(p)]==d;checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(raw(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
assert len(sys.argv)==3;pp=Path(sys.argv[1]);peer=doc(pp,sys.argv[2])
assert peer['source_review_passed']is True and peer['blocking_findings']==[]and peer['proof_acceptance']is peer['full_port_complete']is False
for p,h in peer['checked_files'].items():raw(p,h)
manifest=doc(H/'manifest.json','8c83cd295d06c06a4d4aaa89f4faea5bc5633ef67ab9a0848e518a46e5f8b696')
for p,h in manifest['files'].items():raw(p,h)
freeze=doc(H/'freeze.json','17920614c7148d5c36401de4b2d63f73d1971b47ee17b80f5e6c959255ff1343')
assert freeze['manifest']==ref(H/'manifest.json')
context=doc(H/'concrete-source-context.json','39e6e9921a513394babced5f5dfbce7b6248e6bdbc2c9ac2e56c6f2a26806c00')
assert context['required_context_count']==len(context['required_root_driver_clearance_context_pins'])==132
for p,h in context['required_root_driver_clearance_context_pins'].items():raw(p,h)
gp=H/'build-source.py';generator=raw(gp,'aa461bd13c087fa43195df04fd4c1da60f43b5e1168d8fc56543884e8fce3d19')
ns={'__name__':'root_inert_boundary_driver_generator','__file__':str(gp)};exec(compile(generator,str(gp),'exec'),ns)
params=doc(H/'parameters.resolved.json','63dfd8d3dbf2adb3b847736b189b40eda6a516064a63a1752800e78d4328f71c')
refs=ns['validate_parameters'](params);baselines={name:raw(ns['OLD']/name,h)for name,h in ns['BASELINES'].items()};metadata={}
for key,r in refs.items():
 b=raw(r['path'],r['sha256'])
 if key.endswith('_root')or key in ('binding','selected_history','preparation_acceptance_contract'):metadata[key]=json.loads(b)
expected,conservation=ns['render'](params,baselines,metadata)
for name,b in expected.items():assert raw(H/name)==b
assert checked[str(H/'review.py')]=='49685c24f2bb98ba327d30c56f5b355b02f3ee8c14dd1a3527e465f872e27920'
def defs(b):
 s=b.decode();return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
old,new=defs(baselines['review.py']),defs(expected['review.py']);assert old.keys()==new.keys()and len(new)==22
assert {k for k in old if old[k]!=new[k]}=={'capsule_pins','main'}
for k in old:
 if k in ('capsule_pins','main'):
  assert old[k].count('8192')==1 and new[k]==old[k].replace('8192','16384')
 else:assert old[k]==new[k]
for p,h in conservation['source_dependencies'].items():raw(p,h)
closure=doc(H/'writer-closure-requirements.json');writer=metadata['writer_root']
assert closure['required_writer_root_checked_files']==writer['checked_files']and len(writer['checked_files'])==65
for p,h in {**closure['fixed_source_control_pins'],**writer['checked_files']}.items():raw(p,h)
assert all(checked.get(p)==h for p,h in context['required_root_driver_clearance_context_pins'].items())
capture=raw(H/'canonical_capture.py','7453207d8d8939fd809dc0347963d9734e153dae2edabb8ecc4769aee51c51c4')
assert b'MAX_FILES=16384'in capture or b'MAX_FILES = 16384'in capture
command=doc(H/'command-template.json');argv=command['argv']
assert len(argv)==9 and argv[6]==argv[7]==checked[str(H/'review.py')]and argv[-1]is None
assert hashlib.sha256(argv[4].encode()).hexdigest()=='3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694'
cap=doc(H/'capsule-template.json');assert len(cap)==20 and cap['input_refs']=={}and cap['recorded_utc']is None
assert cap['root_source_review']=={'path':str(C/(P+'final-boundary-review-root-source-review-v5.json')),'sha256':None}
assert all(cap[k]is False for k in ('actual_review_authorized','all_relevant_controls_listed','no_intervening_command_jobs','proof_acceptance','full_port_complete'))
raw(Path(__file__).resolve())
record={'schema':'persistent_string_promotion_final_boundary_review_root_source_review_v5','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source':ref(H/'review.py'),'checked_files':dict(sorted(checked.items())),'independent_source_review':ref(pp),'writer_root_source_clearance':refs['writer_root'],'all20_other_definitions_byte_identical':True,'two_count_literals_only_in_changed_definitions':True,'exact_changed_assignments':conservation['changed_assignments'],'complete_65_entry_writer_source_context_rehashed':True,'complete_132_entry_required_context_rehashed':True,'exact_generator_reconstruction_verified':True,'exact_loader_source_argument_handoff_verified':True,'source_review_passed':True,'blocking_findings':[],'actual_boundary_review_passed':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
out=C/(P+'final-boundary-review-root-source-review-v5.json');b=(json.dumps(record,sort_keys=True,indent=2)+'\n').encode();out.open('xb').write(b)
print(json.dumps({'root_review':str(out),'sha256':hashlib.sha256(b).hexdigest(),'checked_files':len(checked),'full_port_complete':False}))
