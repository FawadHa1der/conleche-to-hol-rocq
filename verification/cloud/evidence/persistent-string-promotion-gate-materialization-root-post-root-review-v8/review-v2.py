"""Root source-only reconstruction and conservation check of concrete post/issuer V8."""
import ast,datetime,hashlib,json,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';P='persistent-string-promotion-'
H=E/(P+'gate-materialization-root-post-source-v8');O=E/(P+'gate-materialization-root-launch-v8');checked={}
def raw(p,h=None):
 p=Path(p);s=p.lstat();assert p.is_relative_to(C) and p.resolve()==p and stat.S_ISREG(s.st_mode) and s.st_nlink==1 and s.st_size<=16*2**20,p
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
peers=[]
for p,h in zip(sys.argv[1::2],sys.argv[2::2]):
 v=doc(p,h);assert v['source_review_passed'] is True and v['blocking_findings']==[] and v['proof_acceptance'] is v['full_port_complete'] is False
 records(v['checked_files']);peers.append(ref(p))
generator_peer=doc(E/(P+'gate-materialization-root-post-independent-source-v8/review.json'),'4183b6231c9059b4bef2c230f8946d19e3b9228bf321def1b5eed999ec63a66a')
assert generator_peer['generator_review_passed'] is True and generator_peer['blocking_findings']==[]
records(generator_peer['checked_files'])
manifest=doc(H/'concrete-source-v1/manifest.json','2384e2b227ae1f63c7a6a479508dc5b89cdf3dfebcdb9bbaf91eb24cede6ebb4')
for p,h in manifest['files'].items():assert len(raw(p,h))==manifest['file_sizes'][p]
doc(H/'concrete-source-v1/freeze.json','881f285f452e465afa17e79113642dcac47d79e08dcf7b13921b37b98ca97ab1')
gp=H/'build-source.py';g=raw(gp,'df0481aa9fbf5a6068659390511bc8b52e663de4f2a5cbd281b5b1c69314ae88');ns={'__name__':'root_inert_v8_generator','__file__':str(gp)};exec(compile(g,str(gp),'exec'),ns)
baselines={n:raw(ns['OLD']/n,h) for n,h in ns['BASELINES'].items()}
params=doc(H/'concrete-source-v1/parameters.json','0d9581766181edab9353a09169a9a29270159ed13d82b58c4b23015d50c87cbb')
fragment=raw(H/'current_base.py','768cba84ccec3d95317ccc03767e732dda4eea4df47338b71af16c9ec884e401').decode()
expected,report=ns['render_post'](params,baselines,fragment);issue,ireport=ns['render_issue'](params,baselines);expected.update(issue)
assert set(expected)=={'review-writer.py','post-command-template.json','build-post-request.py','issue-request.py'}
for n,b in expected.items():assert raw(O/n)==b
old,new=baselines['review-writer.py'],expected['review-writer.py'];assert defs(old)==defs(new) and len(defs(new))==26
changed={'H','SELF','OUT','ACCEPTANCE','COLLECTION','WRITER','WRITER_REVIEW','COMMAND','TERMINAL'}
def globals_(b):return {n.targets[0].id:n for n in ast.parse(b).body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
a,b=globals_(old),globals_(new);assert a.keys()==b.keys();assert {n for n in a if ast.dump(a[n])!=ast.dump(b[n])}==changed
project=lambda x:[ast.dump(n) for n in ast.parse(x).body if not(isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id in changed)]
assert project(old)==project(new)
assert defs(baselines['issue-request.py'])==defs(expected['issue-request.py']) and len(defs(expected['issue-request.py']))==3
assert defs(baselines['build-post-request.py'])==defs(expected['build-post-request.py'])
assert '0<len(pins)<=16384' in new.decode() and "<=120" in defs(new)['main'] and "<=120" in defs(new)['verify']
assert 'expected_count<=16382 and expected_bytes<=2*2**30' in expected['issue-request.py'].decode()
t0=json.loads(baselines['post-command-template.json']);t1=json.loads(expected['post-command-template.json']);assert len(t0['argv'])==len(t1['argv'])==10
assert {i for i,(x,y) in enumerate(zip(t0['argv'],t1['argv'])) if x!=y}=={5,6,7}
t1['argv'][5:8]=t0['argv'][5:8];assert t0==t1
for r in params['descriptors'].values():raw(r['path'],r['sha256'])
writer=doc(params['descriptors']['writer_review']['path'],'767ba2be785339b5fe38163152edc40ce41408a9a19a539a97f8ac9a5ab9566e');assert writer['source_review_passed'] is True and writer['blocking_findings']==[]
prep=doc(params['descriptors']['preparation_acceptance']['path'],'a2634904ebae164578a9bda4dcc2e1233d8fae5b1c33dc98ade8ba56fdcc5db1');assert prep['actual_full_preparation_accepted'] is True and prep['actual_tool_terminal_exit_code']==0
for v in (writer,prep):assert v['proof_acceptance'] is v['full_port_complete'] is False
# Full prior writer and refusal source/metadata context; no selected payload-map traversal.
records(writer['checked_files'])
for n in ('review.py','attempt01-tool-return.json','attempt02-tool-return.json','derivation-v2.json'):raw(Path(__file__).parent/n)
raw(Path(__file__).resolve())
common={'issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checked_files':dict(sorted(checked.items())),'source_review_passed':True,'blocking_findings':[],'exact_reviewed_generator_reconstruction_verified':True,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
post={**common,'schema':'persistent_string_promotion_gate_materialization_root_post_root_source_review_v8','source':ref(O/'review-writer.py'),'independent_source_review':peers[0],'all_26_predecessor_definitions_byte_identical':True,'changed_module_assignments':sorted(changed),'all_remaining_module_AST_identical':True,'exact_writer_post_guard_argument_routes_verified':True,'source_freshness_120_seconds_unchanged':True,'actual_capture_acceptance_resolved':True,'actual_post_helper_executed':False}
issuer={**common,'schema':'persistent_string_promotion_gate_materialization_issuer_root_source_review_v8','source':ref(O/'issue-request.py'),'independent_review':peers[1],'three_definitions_byte_identical':True,'capsule_count_cap_with_two_reserved_slots':16382,'actual_writer_request_issued':False}
outputs=[]
for suffix,v in [('gate-materialization-root-post-root-source-review-v8.json',post),('gate-materialization-issuer-root-source-review-v8.json',issuer)]:
 p=C/(P+suffix);assert not p.exists();data=(json.dumps(v,sort_keys=True,indent=2)+'\n').encode();outputs.append((p,data))
for p,data in outputs:
 p.open('xb').write(data);print(json.dumps({'review':str(p),'sha256':hashlib.sha256(data).hexdigest(),'checked_files':len(checked),'full_port_complete':False}))
