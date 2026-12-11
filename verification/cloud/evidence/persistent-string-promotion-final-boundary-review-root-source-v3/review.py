"""Root generation/source-only review; no actual boundary execution."""
import argparse,ast,datetime,hashlib,json
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--peer-path',required=True);p.add_argument('--peer-sha256',required=True);args=p.parse_args()
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-final-boundary-review-source-v3';checked={}
def read(p,d=None):
 p=Path(p);b=p.read_bytes();s=hashlib.sha256(b).hexdigest();assert d is None or s==d,(str(p),s,d);assert str(p)not in checked or checked[str(p)]==s;checked[str(p)]=s;return b
def doc(p,d=None):return json.loads(read(p,d))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
manifest=doc(H/'manifest.json','d76e5bb85c63722c15596b3b3e1a2ed9d225d2c0004608ccb5f6742a522d8de5')
assert len(manifest['checked_files'])==manifest['file_count']==65
for path,digest in manifest['checked_files'].items():read(path,digest)
freeze=doc(H/'freeze.json');assert freeze['manifest']==ref(H/'manifest.json') and freeze['source']==ref(H/'review.py')
assert [freeze[k]for k in ['fictional_protocol_checks','mocked_lifecycle_checks','pure_loader_routing_checks']]==[57,15,6]
peer=doc(args.peer_path,args.peer_sha256)
assert peer['source_review_passed']is True and peer['blocking_findings']==[]
assert peer['proof_acceptance']is peer['full_port_complete']is False
for path,digest in peer['checked_files'].items():read(path,digest)
oldp=E/'persistent-string-promotion-final-boundary-review-source-v2/review.py';old=ast.parse(read(oldp,'af9593df5b1547000274bf5c8b481048f6bb320c33153d78691761b616ee3f1b'));new=ast.parse(read(H/'review.py','119cc32ffd653b94b94ee329caedcff01f34f5e2eedff4514a690d9e45a84177'))
allowed={'CAPSULE','GATE','HERE','OUT','REQUIRED_CONTROL_PINS','ROOT_PREPARATION_ACCEPTANCE','ROOT_REVIEW','SOURCES'}
def defs(tree):return {n.name:ast.dump(n,include_attributes=False)for n in tree.body if isinstance(n,(ast.ClassDef,ast.FunctionDef))}
assert defs(old)==defs(new) and len(defs(new))==22
def fixed(tree):return [ast.dump(n,include_attributes=False)for n in tree.body if not(isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id in allowed for t in n.targets))]
assert fixed(old)==fixed(new)
def assignments(tree):return {t.id:ast.dump(n.value,include_attributes=False)for n in tree.body if isinstance(n,ast.Assign)for t in n.targets if isinstance(t,ast.Name)}
oa,na=assignments(old),assignments(new);assert set(oa)==set(na)and {k for k in oa if oa[k]!=na[k]}==allowed
ns={'__name__':'_root_source_metadata','__file__':str(H/'review.py')};exec(compile(new,str(H/'review.py'),'exec'),ns)
contract=doc(H/'CONTRACT.json');assert contract['source']==ref(H/'review.py')
assert contract['fixed_source_dependencies']=={str(p):d for p,d in ns['SOURCES'].values()}
assert contract['explicit_bootstrap_source_pins']==ns['BOOTSTRAP_SOURCES']
assert contract['fixed_capture_source_census']=={'input_bytes_per_pass':1447178310,'input_files':4406,'scope':'Reviewed source constants only; no actual input observation by source author.'}
assert ns['CAPSULE']==C/'persistent-string-promotion-final-boundary-review-root-capsule-v5.json' and ns['OUT']==E/'persistent-string-promotion-final-boundary-review-v5'
assert ns['ROOT_PREPARATION_ACCEPTANCE']==C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v5.json' and ns['GATE']==E/'persistent-string-promotion-boundary-bindings-v5/root-one-shot-gate.json'
assert ns['ROOT_REVIEW']==C/'persistent-string-promotion-final-boundary-review-root-source-review-v3.json'
for p,d in ns['SOURCES'].values():read(p,d)
for p,d in ns['BOOTSTRAP_SOURCES'].items():read(p,d)
for p,d in ns['REQUIRED_CONTROL_PINS'].items():read(p,d)
writerp=C/'persistent-string-promotion-gate-materialization-root-source-review-v2.json';writer=doc(writerp,'cc105cb21b3ac1ab9aede6864c14bc55d49b52e44f229b99ed7681cfb3a7142d')
assert writer['source_review_passed']is True and writer['blocking_findings']==[]
wc=doc(H/'writer-closure-requirements.json');assert wc['required_writer_root_source_review']==ref(writerp)
assert wc['required_writer_root_checked_files']==manifest['required_writer_root_context_bound_without_dereference']==writer['checked_files'] and len(writer['checked_files'])==74
for p,d in {**wc['fixed_source_control_pins'],**writer['checked_files']}.items():read(p,d)
command=doc(H/'command-template.json','f49d25be030981982a98265c47107474c3cf8e6001ebb02a122486aea3938f31');argv=command['argv']
loader=read(E/'hol-completed-audit-failure-preservation-source-v1/exact-source-dispatch-guard.py.txt','3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694')
assert len(argv)==9 and argv[:4]==['/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12','-I','-B','-c'] and argv[4]==loader.decode() and argv[5]==str(H/'review.py') and argv[6]==argv[7]==checked[str(H/'review.py')] and argv[8]is None
assert command['capsule_path']==str(ns['CAPSULE'])
cap=doc(H/'capsule-template.json','b4a2227fabfcaaa901a1daff503a9d010cfb2cdfd312b2ed64b9e9ee2664bbf0');assert len(cap)==20 and set(cap)==set(ns['CAPSULE_FIELDS'].split()) and cap['source']==ref(H/'review.py') and cap['root_source_review']=={'path':str(ns['ROOT_REVIEW']),'sha256':None}
terminal=doc(H/'terminal-collection-contract.json','0e9e9f549f669518378c22a8852c9abe5bdf4e5d034221c0bcd37b9330f09be0')
read(Path(__file__).resolve())
record={'schema':'persistent_string_promotion_final_boundary_review_root_source_review_v3','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source':ref(H/'review.py'),'checked_files':dict(sorted(checked.items())),'independent_source_review':ref(args.peer_path),'writer_root_source_clearance':ref(writerp),'all_22_definitions_and_other_module_ast_conserved':True,'exact_changed_assignments':sorted(allowed),'complete_74_entry_writer_source_context_rehashed':True,'exact_loader_source_argument_handoff_verified':True,'source_protocol_author_checks':78,'source_review_passed':True,'blocking_findings':[],'actual_boundary_review_passed':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
raw=(json.dumps(record,indent=2,sort_keys=True,allow_nan=False)+'\n').encode();ns['ROOT_REVIEW'].open('xb').write(raw)
print(json.dumps({'root_review':{'path':str(ns['ROOT_REVIEW']),'sha256':hashlib.sha256(raw).hexdigest()},'checked_files':len(checked),'source_review_passed':True,'execution_authorization':False,'full_port_complete':False}))
