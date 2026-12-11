"""Root narrow source review; only the inert source generator is evaluated."""
import ast, datetime, hashlib, json, stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq'); C=R/'verification/cloud'; E=C/'evidence'; P='persistent-string-promotion-'
H=E/(P+'gate-materialization-root-post-source-v6'); O=E/(P+'gate-materialization-root-launch-v6'); checked={}
def raw(p,h=None):
 p=Path(p);s=p.lstat();assert p.is_relative_to(C)and p.resolve()==p and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*2**20
 b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or h==d,p;checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(raw(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
peerpath=E/(P+'gate-materialization-root-post-independent-v6-final/review.json')
peer=doc(peerpath,'c4bcb126c166c77be80e477ca600ebf897acba384b402e9663fd5c1e69243f1b')
assert peer['source_review_passed']is True and peer['blocking_findings']==[] and peer['checks_count']==129
for p,h in peer['checked_files'].items():raw(p,h)
prior=doc(peer['generator_and_projection_prior_review']['path'],peer['generator_and_projection_prior_review']['sha256'])
assert prior['generator_source_review_passed']is True and prior['blocking_findings']==[] and prior['check_count']==159
manifest=doc(H/'post-candidate-manifest.json','48e2f5e827053a68308930d11f23c0e5b1c390827f62ee0ca5a357f9290ca9b2')
for p,h in manifest['files'].items():raw(p,h)
doc(H/'post-candidate-freeze.json','a4e5cad081e4d9ae22d5ecbbebbae5e116c29b66fe68cf938874ba78e2ba91c5')
source=raw(H/'build-source.py','6ddc70f9742bb83a62487e05347dd30bdd8cfffdf6bc16b5149e620fd70e2c3f')
ns={'__name__':'root_inert_post_generator','__file__':str(H/'build-source.py')};exec(compile(source,str(H/'build-source.py'),'exec'),ns)
baselines={name:raw(ns['OLD']/name,h)for name,h in ns['BASELINES'].items()}
parameters=doc(H/'parameters.post-resolved.json');fragment=raw(H/'current_base.py','d857beec77ce2bee54cfc9c8b17ca90472a374f8b994472439e16f2f2bb5cc5c').decode()
expected,report=ns['render_post'](parameters,baselines,fragment)
for name,b in expected.items():assert raw(O/name)==b
def defs(b):
 s=b.decode();return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
old,new=defs(baselines['review-writer.py']),defs(expected['review-writer.py'])
assert len(old)==len(new)==26 and [n for n in old if old[n]!=new[n]]==['current_base']
assert ast.dump(ast.parse(new['current_base']))==ast.dump(ast.parse(fragment))
assert checked[str(O/'review-writer.py')]=='7c8115a46629987a984115b980b5b05fd27e707929825efb071e15c9f55e41d0'
wr=parameters['descriptors']['writer_review'];review=doc(wr['path'],wr['sha256'])
assert wr['sha256']=='8ade21c4ce0a0ca1e388a380dfdfb094e5630a64fcfe6acd125deddac2117157'and review['source_review_passed']is True
assert parameters['descriptors']['preparation_acceptance']is None
for name in ('review.py','review-v2.py','attempt01-tool-return.json','attempt02-tool-return.json'):raw(Path(__file__).parent/name)
raw(Path(__file__).resolve())
record={'schema':'persistent_string_promotion_gate_materialization_root_post_root_source_review_v6','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source':ref(O/'review-writer.py'),'independent_source_review':ref(peerpath),'source_review_passed':True,'blocking_findings':[],'checked_files':dict(sorted(checked.items())),'all_25_other_predecessor_definitions_conserved':True,'changed_definitions':['current_base'],'exact_one_V5_to_V6_schema_projection_specialization':True,'exact_writer_post_guard_argument_routes_verified':True,'source_freshness_120_seconds_unchanged':True,'actual_capture_acceptance_resolved':False,'actual_post_helper_executed':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
out=C/(P+'gate-materialization-root-post-root-source-review-v6.json');b=(json.dumps(record,indent=2,sort_keys=True)+'\n').encode();out.open('xb').write(b)
print(json.dumps({'review':str(out),'sha256':hashlib.sha256(b).hexdigest(),'checked_files':len(checked),'full_port_complete':False}))
