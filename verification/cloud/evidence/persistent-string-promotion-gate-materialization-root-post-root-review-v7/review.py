"""Root source-only reconstruction of three concrete post V7 files."""
import ast,datetime,hashlib,json,stat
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
peerpath=C/(P+'gate-materialization-root-post-independent-source-review-v7.json');peer=doc(peerpath,'ff7f18870b9b42c1fcd826b6e7ea2411c21c1495926c4709854c169adf6cebaf')
assert peer['source_review_passed']is True and peer['blocking_findings']==[]and peer['checks_count']==63
for p,h in peer['checked_files'].items():raw(p,h)
pr=peer['generator_and_projection_prior_review'];prior=doc(pr['path'],pr['sha256']);assert pr['sha256']=='ecae4bf9def593c8a6cc29fe42c64a85bf9cd15cac1f8f09cdf2c3246e75bacf'
assert prior['source_review_passed']is True and prior['blocking_findings']==[]
for p,h in prior['checked_files'].items():raw(p,h)
manifest=doc(H/'concrete-post-v1/manifest.json','cdb1d37a7fa162cd1ace3b382a02ffc532f155d2d963395a78e2ff8c6d11d041')
for p,h in manifest['files'].items():assert len(raw(p,h))==manifest['file_sizes'][p]
doc(H/'concrete-post-v1/freeze.json','a231c0f35410049b8113e34c80e3662cace9e230a1fcaf968e9d1c63189b6170')
gp=H/'revision2/build-source.py';source=raw(gp,'0e2c67b30701911a1e1effd7aba0a4d8e702357793f1ce9f676366e8cef71afe')
ns={'__name__':'root_inert_post_generator','__file__':str(gp)};exec(compile(source,str(gp),'exec'),ns)
baselines={name:raw(ns['OLD']/name,h)for name,h in ns['BASELINES'].items()}
parameters=doc(H/'concrete-post-v1/parameters.json','dafa79a1ab1db230827f9b8bb31e71ed4c8728dc3ee421c881a2da9b0e5a9c0a')
fragment=raw(H/'revision2/current_base.py','768cba84ccec3d95317ccc03767e732dda4eea4df47338b71af16c9ec884e401').decode()
expected,report=ns['render_post'](parameters,baselines,fragment)
assert set(expected)=={'review-writer.py','build-post-request.py','post-command-template.json'}
for name,b in expected.items():assert raw(O/name)==b
def defs(b):
 s=b.decode();return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
old,new=defs(baselines['review-writer.py']),defs(expected['review-writer.py']);assert old.keys()==new.keys()and len(new)==26
assert {n for n in old if old[n]!=new[n]}=={'current_base','inventory_and_journals'}
assert ast.dump(ast.parse(new['current_base']))==ast.dump(ast.parse(fragment))
assert old['inventory_and_journals'].count('0<len(pins)<=8192')==1
assert new['inventory_and_journals']==old['inventory_and_journals'].replace('0<len(pins)<=8192','0<len(pins)<=16384')
assert '120'in old['verify']and old['verify']==new['verify']
assert checked[str(O/'review-writer.py')]=='54d21a3f802282a2850104d534ddecd450e2f5c0440035732a8d456443fd536d'
wr=parameters['descriptors']['writer_review'];review=doc(wr['path'],wr['sha256'])
assert wr['sha256']=='77fa577f7faf91b25215a5a897f5cc7dd82e15392caf75a16920d437c177d8fa'and review['source_review_passed']is True and review['blocking_findings']==[]
assert parameters['descriptors']['preparation_acceptance']['sha256']is None and not(O/'issue-request.py').exists()
raw(Path(__file__).resolve())
record={'schema':'persistent_string_promotion_gate_materialization_root_post_root_source_review_v7','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source':ref(O/'review-writer.py'),'independent_source_review':ref(peerpath),'source_review_passed':True,'blocking_findings':[],'checked_files':dict(sorted(checked.items())),'all_24_other_predecessor_definitions_conserved':True,'changed_definitions':['current_base','inventory_and_journals count cap only'],'exact_writer_post_guard_argument_routes_verified':True,'source_freshness_120_seconds_unchanged':True,'actual_capture_acceptance_resolved':False,'issuer_final_source_clearance_claimed':False,'actual_post_helper_executed':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
out=C/(P+'gate-materialization-root-post-root-source-review-v7.json');b=(json.dumps(record,indent=2,sort_keys=True)+'\n').encode();out.open('xb').write(b)
print(json.dumps({'review':str(out),'sha256':hashlib.sha256(b).hexdigest(),'checked_files':len(checked),'full_port_complete':False}))
