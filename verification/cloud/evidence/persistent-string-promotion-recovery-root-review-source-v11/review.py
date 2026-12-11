"""Root V11 source review; no preparation, process scan, gate or proof execution."""
import ast,datetime,hashlib,json,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-recovery-gate-source-v11';checked={}
def read(p,h=None):
 p=Path(p);s=p.lstat();assert p.is_absolute() and p.resolve(strict=True)==p and stat.S_ISREG(s.st_mode) and s.st_nlink==1,str(p)
 b=p.read_bytes();a=p.lstat();assert all(getattr(s,k)==getattr(a,k)for k in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns')),str(p)
 d=hashlib.sha256(b).hexdigest();assert h is None or h==d,(str(p),d,h);assert str(p)not in checked or checked[str(p)]==d;checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(read(p,h))
def defs(s):return {n.name:n for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def assignments(s):return {n.targets[0].id:n.value for n in ast.parse(s).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
def shape(n):return ast.dump(n,include_attributes=False)
assert len(sys.argv)==3
peerpath=Path(sys.argv[1]);assert peerpath==C/'persistent-string-promotion-recovery-independent-source-review-v11.json'
peer=doc(peerpath,sys.argv[2]);assert peer['source_review_passed']is True and peer.get('blocking_findings',[])==[] and peer['proof_acceptance']is peer['full_port_complete']is False
for p,h in peer['checked_files'].items():read(p,h)
manifest=doc(H/'manifest.json','e366db68882884f182995363305de56d8ce38ac3a58d0f6ca14ac5a8a9c52c22')
assert len(manifest['checked_files'])==111
for p,h in manifest['checked_files'].items():read(p,h)
doc(H/'freeze.json','4594610a523f0ecda160a5d08c31181dc1187e73e69ce44df4df965e4eba228c')
doc(C/'persistent-string-promotion-recovery-source-candidate-v11.json','36e84a53340f7114301f863fc7c2aef9f059118d4bdf44ea378252b74c7309fc')
doc(H/'freeze-tool-return.json')
planpath=C/'persistent-string-promotion-launcher-candidate-v11.json';plan=doc(planpath,'5dc538339ccb3f91b84a94fb17ddae280ca55b84555ed380a1988944ac71176e')
assert plan['schema']=='persistent_string_promotion_recovery_source_plan_v11'
assert len(plan['source_inputs'])==770 and len(plan['actual_anchors'])==18 and all(v is None for v in plan['actual_anchors'].values())
assert all(plan[k]is False for k in ('ready','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'))
for p,h in plan['source_inputs'].items():read(p,h)
gpath=E/'run-persistent-string-promotion-guard-v11.py';opath=E/'launch-persistent-string-promotion-actual-v11.py'
guard=read(gpath,'582ff6cf0e2640a768235bcdf5d9d195dd2ade43137f37b171c7c50737aa58ea').decode()
outer=read(opath,'f9cf4cf01a45b497a28a1de88deb114c8fd54e7895e44c3c75fe40c8ad266152').decode()
oldguard=read(E/'run-persistent-string-promotion-guard-v10.py','a90388f86cb6221976e3562a3162756edccfa8e508809e96f88ce7cfb933154a').decode()
oldouter=read(E/'launch-persistent-string-promotion-actual-v10.py','790d5c14700c0746ba3578c870171632a3f58c6612402ce49c21e694aafda2e7').decode()
for old,new,allowed in [(oldguard,guard,{'v7_source_authority','main_v7'}),(oldouter,outer,{'preflight_v7','main_v7'})]:
 a,b=defs(old),defs(new);assert set(a)<=set(b);assert {n for n in a if shape(a[n])!=shape(b[n])}==allowed
 for n in a:
  if n not in allowed:assert ast.get_source_segment(old,a[n])==ast.get_source_segment(new,b[n]),n
migration=read(H/'source_migration.py','acd8f18fc7a561196bc0b4eec6b6198732d0200230f62afc998695c94ff7417f').decode()
helper=read(H/'recovery_operational_v11.py','df8bb6ce5aeab71a49c9ce675f7655a7e1bf6d791cb016cecddc7298585d56b1').decode()
oldmigration=read(E/'persistent-string-promotion-recovery-gate-source-v10/source_migration.py','54e6e9cfcd1ad403185e9bf238d5f5e919f1e5712b513945e311672dce9aecd5').decode();assert migration.startswith(oldmigration)
oldhelper=read(E/'persistent-string-promotion-recovery-gate-source-v10/recovery_operational_v10.py','424a4e0f78b1c93a16caa74087af226ab4819a2df175763dfd1c9c3ff2ff3685').decode();a,b=defs(oldhelper),defs(helper)
assert set(a)<=set(b) and {n for n in a if shape(a[n])!=shape(b[n])}=={'v10_historical_checked_map','later_history','validate'}
for n in a:
 if n not in {'v10_historical_checked_map','later_history','validate'}:assert ast.get_source_segment(oldhelper,a[n])==ast.get_source_segment(helper,b[n]),n
mt=ast.parse(migration);mn=[n for n in mt.body if isinstance(n,(ast.Assign,ast.FunctionDef,ast.ClassDef))];names=set(defs(migration));constants=set(assignments(migration))
for s in (guard,outer):
 selected=[n for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))and n.name in names or isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in constants]
 assert [shape(n)for n in selected]==[shape(n)for n in mn]
ga,oa=assignments(guard),assignments(outer)
assert ast.literal_eval(ga['V7_PLAN_SHA'])==checked[str(planpath)] and ast.literal_eval(ga['V7_OUTER_SHA'])==checked[str(opath)]
assert ast.literal_eval(oa['V7_PLAN_SHA'])==checked[str(planpath)]
for n,h in ast.literal_eval(ga['HELPERS']).items():read(C/(n+'.py'),h)
assert ast.literal_eval(ga['V7_MODULES'])==plan['modules']
for value in plan['modules'].values():read(value['path'],value['sha256'])
recipe=doc(plan['current_recipe']['path'],plan['current_recipe']['sha256']);assert plan['current_recipe']['sha256']=='6cb5364ce529e1e9ecb998cbc873891d7785840c0b01355c05faa38cf6d21ca1'
assert plan['command_argv']==recipe['command_argv'] and plan['resource_contract']==recipe['resource_contract'] and plan['expected_reuse']==577 and plan['expected_fresh']==117
deps=doc(recipe['plan']['path'],recipe['plan']['sha256']);pins=doc(recipe['pins']['path'],recipe['pins']['sha256'])
assert len(deps['modules'])==len(deps['order'])==len(pins)==plan['source_modules']==694 and sum(len(x['imports'])for x in deps['modules'].values())==plan['import_edges']==6675
assert pins['AguaLArenaPoolCopy0']=='51671305ba1c9b5ea92a060a8461e0be228f1f1f839b5f25d3ea70dd1f6a564d' and pins['AguaLArenaPoolCopy0Loop']=='9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6'
for name,row in deps['modules'].items():assert row['sha256']==pins[name];read(R/row['path'],row['sha256'])
assert recipe['failed_v4_generation_reusable_or_accepted']is recipe['failed_v5_generation_reusable_or_accepted']is False
component=doc(H/'draft02/component-manifest.json','0638f38c21791c9c5bd703bb66464b28b59e8dca4808ea6d669e426f95474b5d')
for p,value in component['files'].items():read(p,value['sha256'])
summary=doc(H/'draft02-independent-review-v1/component-summary.json','245ecca9a159fdc765d5eaa23b0de49885da209cde2a895629f49d7b91229bcd');assert summary['independent_checks_passed']==105 and summary['component_source_review_passed']is True
matpath=E/'persistent-string-promotion-boundary-builder-source-v6/materialize_boundary.draft.py';mat=read(matpath,'2c476048b5e84120214aa21608492c830ac6825fdab7fee5c2eafd1c473033ac').decode();sources=ast.literal_eval(assignments(mat)['SOURCES'])
assert sources['source_root'][1]is sources['source_peer'][1]is None
assert sources['source_root'][0]==str(C/'persistent-string-promotion-recovery-root-source-review-v11.json') and sources['source_peer'][0]==str(peerpath)
read(Path(__file__))
record={'schema':'persistent_string_promotion_recovery_root_source_review_v11','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_review_passed':True,'blocking_findings':[],'checked_files':dict(sorted(checked.items())),'independent_source_review':{'path':str(peerpath),'sha256':sys.argv[2]},'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=C/'persistent-string-promotion-recovery-root-source-review-v11.json'
with p.open('x')as f:json.dump(record,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'root_source_review':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'checked_files':len(checked),'actual_source_modules_hashed':694,'materializer_final_pins_pending':True,'execution_authorization':False,'full_port_complete':False}))
