"""Root writer V5 source-only path conservation review; no operational entrypoint."""
import ast,datetime,hashlib,json,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';P='persistent-string-promotion-'
H=E/(P+'gate-materialization-source-v5');OLD=E/(P+'gate-materialization-source-v4');checked={}
def raw(p,h=None):
 p=Path(p);s=p.lstat();assert p.is_relative_to(C)and p.resolve()==p and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*2**20
 b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or d==h,p
 a=p.lstat();assert all(getattr(s,k)==getattr(a,k)for k in ('st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'))
 assert str(p)not in checked or checked[str(p)]==d;checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(raw(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def defs(s):return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
assert len(sys.argv)==3;pp=Path(sys.argv[1]);peer=doc(pp,sys.argv[2])
assert peer['source_review_passed']is True and peer['blocking_findings']==[]and peer['proof_acceptance']is peer['full_port_complete']is False
for p,h in peer['checked_files'].items():raw(p,h)
manifest=doc(H/'manifest.json','2da33b8c329a8c999f323865bfc5c89aeabe9db9a1a07a21f2f0fe5286dd328f')
for p,row in manifest['files'].items():
 assert set(row)=={'path','sha256','bytes'}and row['path']==p
 assert len(raw(p,row['sha256']))==row['bytes']
doc(H/'freeze.json','cef68d8b3fa5ebaae37516168e00aea938d06dd0387f898a547639905dea295f')
old=raw(OLD/'materialize.py','0084dae03b1b637a6c36526914ae8d05772c0ea76acb207ff4ff1e21e517e546').decode()
new=raw(H/'materialize.py','de5a060168f8a68851948289f20daa191035bfb0f0da35daae5a2301f67eae77').decode()
changes={
 'SELF':(OLD/'materialize.py',H/'materialize.py'),
 'ATTEMPT':(E/(P+'gate-materialization-v7'),E/(P+'gate-materialization-v8')),
 'REQUEST':(C/(P+'gate-materialization-root-request-v7.json'),C/(P+'gate-materialization-root-request-v8.json')),
 'ROOT_REVIEW':(C/(P+'gate-materialization-root-source-review-v4.json'),C/(P+'gate-materialization-root-source-review-v5.json')),
 'CAPSULE':(C/(P+'final-boundary-review-root-capsule-v7.json'),C/(P+'final-boundary-review-root-capsule-v8.json')),
 'REPORT':(E/(P+'final-boundary-review-v7/independent-final-boundary-review.json'),E/(P+'final-boundary-review-v8/independent-final-boundary-review.json')),
 'BOUNDARY_ACCEPTANCE':(C/(P+'final-boundary-review-root-actual-acceptance-v7.json'),C/(P+'final-boundary-review-root-actual-acceptance-v8.json')),
 'BOUNDARY_COLLECTION':(E/(P+'final-boundary-review-root-launch-v7/tool-terminal-collection.json'),E/(P+'final-boundary-review-root-launch-v8/tool-terminal-collection.json'))}
expected=old
for before,after in changes.values():assert expected.count(str(before))==1;expected=expected.replace(str(before),str(after))
assert expected==new and defs(old)==defs(new)and len(defs(new))==32
def assignments(s):return {n.targets[0].id:n.value for n in ast.parse(s).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
oa,na=assignments(old),assignments(new);assert {k for k in oa if ast.dump(oa[k])!=ast.dump(na[k])}==set(changes)
for k,(_,after)in changes.items():assert ast.literal_eval(na[k].args[0])==str(after)
context=doc(H/'source-context.json','f084fbdb9992701f46b610ae5f4fc0bc0698844be499f929f4ba438a276fe094')
for p,h in context['checked_files'].items():raw(p,h)
failure=doc(context['refusal_disposition']['path'],'f7d1b81f79f473fa73b14262b873c6b5c0a1954af84c570ef2889681c1ca06b0')
assert context['all24_refusal_checked_files_authenticated']==failure['checked_files']and len(failure['checked_files'])==24
assert failure['prior_root_review_not_authority_for_retry']is True and len(failure['missing_root_implementation_pins'])==3
failurepeer=doc(C/(P+'boundary-v7-refusal-independent-review-v1.json'),'c12200520ad8ef398e2ca381baf32b02a75034661f87c11e162e6acc64f8f39d')
assert failurepeer['failure_accountability_review_passed']is True and failurepeer['source_runtime_clearance_complete']is False
assert len(failurepeer['blocking_findings'])==2 and len(failurepeer['root_missing_source_pins'])==3 and len(failurepeer['peer_missing_source_pins'])==5
assert failurepeer['proof_acceptance']is failurepeer['full_port_complete']is False
for p,h in failurepeer['checked_files'].items():raw(p,h)
oldcmd=doc(OLD/'command-template.json');cmd=doc(H/'command-template.json');argv=list(oldcmd['argv']);argv[5:8]=[str(H/'materialize.py'),checked[str(H/'materialize.py')],checked[str(H/'materialize.py')]]
assert cmd==dict(oldcmd,argv=argv,root_request_path=str(changes['REQUEST'][1]))and len(argv)==9 and argv[-1]is None
assert hashlib.sha256(argv[4].encode()).hexdigest()=='3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694'
oldrequest=doc(OLD/'root-request-template.json');request=doc(H/'root-request-template.json');assert request==dict(oldrequest,source=ref(H/'materialize.py'))
terminal=doc(H/'terminal-collection-contract.json');prior=doc(OLD/'terminal-collection-contract.json')
prior.update(collection_path=str(E/(P+'gate-materialization-root-launch-v8/tool-terminal-collection.json')),outcome_path=str(E/(P+'gate-materialization-v8/outcome.json')))
assert terminal==prior
raw(H/'guard-command-template.json','c2f3f443a146087d39b34ee2dcc17a02c48c9fc30921effd36815870c885ed42')
mat=E/(P+'boundary-builder-source-v7/materialize_boundary.py');raw(mat,'428479310665bb196248277517a1f689094603b645132fd2056188c3db226f2d')
mr=doc(C/(P+'boundary-builder-root-source-review-v7.json'),'054d13424e98471c11ba4c73a3cd4b3f4d17ace1e062a6703d33b63bd781daf0');assert mr['source_review_passed']is True and mr['checked_files'][str(mat)]==checked[str(mat)]
assert 'MAX_FILES=16384;MAX_LEAF=256*2**20;MAX_TOTAL=2*2**30'in new and '0<len(pins)<=MAX_FILES-2'in new
assert not(changes['REQUEST'][1]).exists()and not(changes['ATTEMPT'][1]).exists()
raw(Path(__file__).parent/'review.py')
raw(Path(__file__).parent/'attempt01-tool-return.json')
raw(Path(__file__).parent/'derivation-v2.json')
raw(Path(__file__).resolve())
record={'schema':'persistent_string_promotion_gate_materialization_root_source_review_v5','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source':ref(H/'materialize.py'),'independent_source_review':ref(pp),'source_review_passed':True,'blocking_findings':[],'checked_files':dict(sorted(checked.items())),'exact_eight_module_path_substitutions':sorted(changes),'all_32_definitions_byte_identical':True,'all_other_source_bytes_unchanged':True,'exact_loader_to_main_source_hash_handoff_verified':True,'unchanged_materializer_preparation_and_guard_bound':True,'refusal_context':context['refusal_disposition'],'actual_gate_issued':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
scope={'__name__':'root_inert_writer_source_validation','__file__':str(H/'materialize.py')};exec(compile(new,str(H/'materialize.py'),'exec'),scope)
required={str(scope['SELF']):checked[str(H/'materialize.py')],str(scope['MATERIALIZER']):scope['MATERIALIZER_SHA'],str(scope['MATERIALIZER_REVIEW']):scope['MATERIALIZER_REVIEW_SHA']}
assert len(required)==3 and all(checked.get(p)==h for p,h in required.items())
record['exact_proposed_record_passes_unchanged_runtime_source_review']=True
scope['source_review'](record,required,'exact proposed root writer record')
out=C/(P+'gate-materialization-root-source-review-v5.json');b=(json.dumps(record,sort_keys=True,indent=2)+'\n').encode();out.open('xb').write(b)
print(json.dumps({'root_review':str(out),'sha256':hashlib.sha256(b).hexdigest(),'checked_files':len(checked),'full_port_complete':False}))
