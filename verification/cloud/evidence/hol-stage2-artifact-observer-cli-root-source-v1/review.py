"""Root source clearance of the bounded catalog/CLI adapter; no observation."""
import ast,datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';checked={}
def read(p,h=None):
 p=Path(p);b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or h==d,(str(p),d,h);checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(read(p,h))
peer=doc(C/'hol-stage2-artifact-observer-cli-independent-source-review-v1.json','e057909eeb42394a8241000029e1ac3199df21b09bc338be3f696badce095f0e')
assert peer['source_review_passed']and peer['all_tests_passed']and peer['blocking_findings']==[]and peer['independent_tests']==17 and peer['author_reproduced_tests']==52
for p,h in peer['checked_files'].items():read(p,h)
for k in ('author_manifest','author_freeze','author_candidate','narrative','tests'):read(peer[k]['path'],peer[k]['sha256'])
for n,h in [('manifest-v1.json','fe2fe56e2ef9dacc4e7cb1247eade11ce39c495520959d8c875ff83ff1c879dd'),('freeze-v1.json','42645f33482544176f104b89f8ec231940f3bbef5c0d6ce736833b8b377a103e')]:read(E/'hol-stage2-artifact-observer-cli-independent-source-v1'/n,h)
old=ast.parse(read(C/'hol_stage2_artifact_observer_v2.py','bd9240c00b72f7be9227f7be047847bf71b51f2042fc26f436d2f07dbe6501b6'))
new=ast.parse(read(C/'hol_stage2_artifact_observer_cli_v1.py','59f45d85893f1a9ab38194224b92a840b089b331eefcd231954a16df6eeaeb8c'))
named=lambda t:{n.name:n for n in t.body if isinstance(n,(ast.ClassDef,ast.FunctionDef))};a,b=named(old),named(new)
assert set(b)-set(a)=={'_catalog_ingress','_observe_catalog_with_ops','_cli_with_ops'}
for n in a:
 if n!='activate':assert ast.dump(a[n])==ast.dump(b[n]),n
assert [ast.dump(n)for n in old.body if isinstance(n,ast.Assign)]==[ast.dump(n)for n in new.body if isinstance(n,ast.Assign)]
p=C/'hol-stage2-artifact-observer-cli-root-source-review-v1.json'
d={'schema':'hol_stage2_artifact_observer_cli_root_source_review_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checked_files':checked,
 'full_new_ingress_cli_source_and_contract_reviewed':True,'cleared_v2_core_conserved':True,'source_review_passed':True,'author_tests':52,'independent_tests':17,
 'scope':'Bounded anchored catalog ingress joins actual parsed bytes and identities to both complete unchanged observation passes; exact six-argument command and five-field stdout remain compatible with unchanged binder.',
 'runtime_policy_unchanged':{'timeout_seconds':30,'rss_cap_bytes':2**30,'reserve_bytes':7*2**30,'lock':'/workspace/.proof-linux/proof.lock'},
 'actual_nine_field_binder_source_review_issued':False,'actual_catalog':None,'actual_observer':None,'actual_ordinary_job_receipt':None,'actual_tool_terminal':None,
 'ready':False,'execution_authorized':False,'activation_authorized':False,'proof_acceptance':False,'full_port_complete':False}
with p.open('x')as f:json.dump(d,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'root_review':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'checked_file_count':len(checked),'source_review_passed':True,'full_port_complete':False}))
