"""Root Driver V6 source reconstruction and exact issued-record predicate regression."""
import ast,datetime,hashlib,json,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';P='persistent-string-promotion-';H=E/(P+'final-boundary-review-source-v6');checked={}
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
def module(b,p):
 ns={'__name__':'root_source_only','__file__':str(p)};exec(compile(b,str(p),'exec',dont_inherit=True,optimize=0),ns);return ns
def defs(b):
 s=b.decode();return {n.name:ast.get_source_segment(s,n) for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
assert len(sys.argv)==6
pp=Path(sys.argv[1]);peer=doc(pp,sys.argv[2]);assert peer['source_review_passed'] is True and peer['blocking_findings']==[] and peer['proof_acceptance'] is peer['full_port_complete'] is False
records(peer['checked_files'])
manifest=doc(H/'manifest.json',sys.argv[3]);records(manifest['files'])
freeze=doc(H/'freeze.json',sys.argv[4]);assert freeze['manifest']==ref(H/'manifest.json')
context=doc(H/'concrete-source-context.json',sys.argv[5]);contextpins=context['required_root_driver_clearance_context_pins'];assert len(contextpins)==context['required_context_count'];records(contextpins)
gp=H/'build-source.py';g=raw(gp);gen=module(g,gp);oldp=gen['OLD']/'review.py';oldraw=raw(oldp,gen['PINS']['review.py']);newraw=raw(H/'review.py','23384f1a1c7d68d1c478902d432be0b4e0c73d9b8d530f3542fa262dfdb10f68')
expected,paths=gen['transform'](oldraw);assert expected==newraw and defs(oldraw)==defs(newraw) and len(defs(newraw))==22
old=module(oldraw,oldp);new=module(newraw,H/'review.py')
assert defs(oldraw)['source_clearance']==defs(newraw)['source_clearance']
required={str(new['SELF']):checked[str(H/'review.py')],**{str(p):h for p,h in new['SOURCES'].values()},**new['BOOTSTRAP_SOURCES']};assert len(required)==15
records(required)
requirements=doc(H/'required-implementation-pins.json','4659a6c48274dc156b88167daf6af4d1e40b86a048c245205f338fff92667410');assert required==requirements['required_by_unchanged_source_clearance']
bp,bh=new['SOURCES']['builder'];builder=module(raw(bp,bh),bp);modules={'builder':builder}
oldrootp=C/(P+'final-boundary-review-root-source-review-v5.json');oldroot=doc(oldrootp,'bf893f0cba4bb9c543a09aad1a6bd65b81c3b385f11bbb86108f6da974a2aeb6')
oldrequired={str(old['SELF']):gen['PINS']['review.py'],**{str(p):h for p,h in old['SOURCES'].values()},**old['BOOTSTRAP_SOURCES']}
missing={p:h for p,h in oldrequired.items() if oldroot['checked_files'].get(p)!=h};assert missing==old['BOOTSTRAP_SOURCES'] and len(missing)==3
try:old['source_clearance'](oldroot,gen['PINS']['review.py'],dict(oldroot['checked_files']),modules)
except ValueError as e:assert str(e)=='source clearance omits exact implementation'
else:raise AssertionError('exact old issued map unexpectedly passed')
command=doc(H/'command-template.json','f37be26c1d2402619bf1833cba26ccbfcd380203ca2d4009c055ec3c358b983b');argv=command['argv'];assert len(argv)==9 and argv[5:8]==[str(H/'review.py'),required[str(new['SELF'])],required[str(new['SELF'])]] and argv[-1] is None
assert hashlib.sha256(argv[4].encode()).hexdigest()=='3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694'
raw(Path(__file__).resolve())
record={'schema':'persistent_string_promotion_final_boundary_review_root_source_review_v6','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source':ref(H/'review.py'),'independent_source_review':ref(pp),'source_review_passed':True,'blocking_findings':[],'checked_files':dict(sorted(checked.items())),'all22_runtime_definitions_byte_identical':True,'only_changed_module_assignments':sorted(paths),'exact_runtime_required_implementation_pins':required,'all15_implementation_pins_physically_hashed':True,'exact_old_issued_root_map_refused':True,'old_map_missing_bootstrap_pins':missing,'exact_proposed_final_record_passes_unchanged_source_clearance':True,'required_context_pins':contextpins,'complete_context_physically_hashed':True,'actual_boundary_driver_executed':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
assert all(record['checked_files'].get(p)==h for p,h in contextpins.items())
# This exact record is written below; do not synthesize or augment its checked map.
new['source_clearance'](record,required[str(new['SELF'])],dict(record['checked_files']),modules)
# Each actual required implementation entry is necessary under the unchanged predicate.
for p in required:
 bad={**record,'checked_files':{k:v for k,v in record['checked_files'].items() if k!=p}}
 try:new['source_clearance'](bad,required[str(new['SELF'])],dict(record['checked_files']),modules)
 except ValueError as e:assert str(e)=='source clearance omits exact implementation'
 else:raise AssertionError('missing implementation accepted: '+p)
out=C/(P+'final-boundary-review-root-source-review-v6.json');b=(json.dumps(record,sort_keys=True,indent=2)+'\n').encode();out.open('xb').write(b)
print(json.dumps({'review':str(out),'sha256':hashlib.sha256(b).hexdigest(),'checked_files':len(checked),'required_implementation_pins':len(required),'exact_old_root_refused':True,'exact_final_root_passed':True,'full_port_complete':False}))
