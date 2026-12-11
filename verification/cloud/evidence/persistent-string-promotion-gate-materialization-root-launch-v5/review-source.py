"""Root source-only clearance for the writer issue and terminal helper."""
import argparse,ast,datetime,hashlib,json
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--peer-path',required=True);p.add_argument('--peer-sha256',required=True);a=p.parse_args()
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';O=E/'persistent-string-promotion-gate-materialization-root-launch-v5';checked={}
def raw(p,d=None):
 p=Path(p);b=p.read_bytes();s=hashlib.sha256(b).hexdigest();assert d is None or s==d,(str(p),s,d);assert str(p)not in checked or checked[str(p)]==s;checked[str(p)]=s;return b
def doc(p,d=None):return json.loads(raw(p,d))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
pins={'issue-request.py':'c2384ce7f9d089351aa90503365e0379d8b6215d34fcbf40ce1f97ec8918daba','review-writer.py':'401742d78cbdd037756d4cc14067377bd4619de675365d0caf5b844f000f99e4','build-post-request.py':'2a1852654432dd0b68f57e8183f6b325e0d0564faf03a6ee42596144ba57d38f','post-command-template.json':'c5ff6aac2d83d8a6c188295058f4d9282b83646b59df219561df943836066dba'}
for n,d in pins.items():raw(O/n,d)
conservation=doc(O/'conservation.json')
manifest=doc(O/'candidate-manifest.json','b3ff4dc278f6a334db6fe348d8dc56642a16a39107ff9009f6743f8b73900836')
for p,d in manifest['files'].items():raw(p,d)
for p,d in conservation['predecessor_and_source_pins'].items():raw(p,d)
peer=doc(a.peer_path,a.peer_sha256);assert peer['source_review_passed']is True and peer['blocking_findings']==[] and peer['proof_acceptance']is peer['full_port_complete']is False
for p,d in peer['checked_files'].items():raw(p,d)
oldp=E/'persistent-string-promotion-gate-materialization-root-post-source-v1/review.py';old=raw(oldp,'5d4d7081247cea6ed75beeaad399f9d49b0847baf71569e8f491c6f12ae786c1');new=raw(O/'review-writer.py')
def definitions(b):return {n.name:n for n in ast.parse(b).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
od,nd=definitions(old),definitions(new);assert len(od)==25 and set(nd)-set(od)=={'current_base'} and set(od)<=set(nd)
for k in od:
 if k!='verify':assert ast.dump(od[k])==ast.dump(nd[k]),k
expected=ast.unparse(od['verify']).replace("plan = read.doc(mat['ref']('plan'))\n    base = read.doc(plan['base_plan'])","plan = read.doc(mat['ref']('plan'))\n    historical = read.doc(plan['base_plan'])\n    base = current_base(read, mat, plan, historical)").replace("(mat['ref']('plan'), plan['base_plan'])","(mat['ref']('plan'), plan['base_plan'], plan['current_recipe'], mat['ref']('source_migration'))")
assert ast.dump(ast.parse(expected).body[0])==ast.dump(nd['verify'])
ns={'__name__':'_root_post_metadata_source','__file__':str(O/'review-writer.py')};exec(compile(new,str(O/'review-writer.py'),'exec'),ns)
for key in ['WRITER','WRITER_REVIEW','POST','COMMAND','GUARD_COMMAND','TERMINAL']:raw(*ns[key])
assert ns['SELF']==O/'review-writer.py' and ns['COLLECTION']==O/'tool-terminal-collection.json' and ns['OUT']==E/'persistent-string-promotion-gate-materialization-root-post-v5' and ns['ACCEPTANCE']==C/'persistent-string-promotion-gate-materialization-root-actual-acceptance-v5.json'
migration=E/'persistent-string-promotion-recovery-gate-source-v10/source_migration.py';m=raw(migration,'54e6e9cfcd1ad403185e9bf238d5f5e919f1e5712b513945e311672dce9aecd5')
assert 'v10_current_plan' in definitions(m)
command=doc(O/'post-command-template.json');argv=command['argv'];loader=raw(E/'hol-completed-audit-failure-preservation-source-v1/exact-source-dispatch-guard.py.txt','3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694')
assert len(argv)==10 and argv[:4]==['/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12','-I','-B','-c'] and argv[4]==loader.decode() and argv[5]==str(O/'review-writer.py') and argv[6]==argv[7]==pins['review-writer.py'] and argv[8:]==[None,None]
writer_command=doc(ns['COMMAND'][0]);wa=writer_command['argv'];assert len(wa)==9 and wa[5]==str(ns['WRITER'][0]) and wa[6]==wa[7]==ns['WRITER'][1] and wa[8]is None
guard=doc(ns['GUARD_COMMAND'][0]);ga=guard['argv'];assert len(ga)==9 and ga[7]=='/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-bindings-v5/root-one-shot-gate.json' and ga[8]is None and ga[6]=='a90388f86cb6221976e3562a3162756edccfa8e508809e96f88ce7cfb933154a'
raw(Path(__file__).resolve())
record={'schema':'persistent_string_promotion_gate_materialization_root_post_root_source_review_v5','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checked_files':dict(sorted(checked.items())),'source':ref(O/'review-writer.py'),'independent_source_review':ref(a.peer_path),'source_review_passed':True,'blocking_findings':[],'all_24_other_predecessor_definitions_conserved':True,'verify_only_adds_exact_pinned_current_base_and_map_checks':True,'source_freshness_120_seconds_unchanged':True,'exact_writer_post_guard_argument_routes_verified':True,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
path=C/'persistent-string-promotion-gate-materialization-root-post-root-source-review-v5.json';b=(json.dumps(record,indent=2,sort_keys=True,allow_nan=False)+'\n').encode();path.open('xb').write(b);print(json.dumps({'root_review':{'path':str(path),'sha256':hashlib.sha256(b).hexdigest()},'checked_files':len(checked),'source_review_passed':True,'full_port_complete':False}))
