"""Root exact V12 source review. No preparation, process scan, gate or proof execution."""
import ast,datetime,hashlib,json,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-recovery-gate-source-v12';checked={}
def read(p,h=None):
    p=Path(p);s=p.lstat();assert p.is_absolute() and p.resolve(strict=True)==p and stat.S_ISREG(s.st_mode) and s.st_nlink==1,str(p)
    b=p.read_bytes();a=p.lstat();assert all(getattr(s,k)==getattr(a,k)for k in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns')),str(p)
    d=hashlib.sha256(b).hexdigest();assert h is None or h==d,(str(p),d,h);assert str(p)not in checked or checked[str(p)]==d;checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(read(p,h))
def defs(s):return {n.name:n for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def assignments(s):return {n.targets[0].id:n.value for n in ast.parse(s).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
def shape(n):return ast.dump(n,include_attributes=False)
assert sys.flags.isolated and sys.dont_write_bytecode and sys.flags.optimize==0
assert len(sys.argv)==3
peerpath=Path(sys.argv[1]);assert peerpath==C/'persistent-string-promotion-recovery-independent-source-review-v12.json'
assert len(sys.argv[2])==64 and all(x in '0123456789abcdef'for x in sys.argv[2])
peer=doc(peerpath,sys.argv[2]);assert peer['source_review_passed']is True and peer.get('blocking_findings',[])==[] and peer['proof_acceptance']is peer['full_port_complete']is False
for p,h in peer['checked_files'].items():read(p,h)
manifest=doc(H/'manifest.json','671016dd93989d41fab937015bf6c75e43ec935accfe98426dcc38eb7061441c')
assert manifest['file_count']==len(manifest['files'])==38 and len(manifest['declared_physical_source_inputs'])==834
for p,h in manifest['files'].items():read(p,h)
freeze=doc(H/'freeze.json','ba41a8fd98c0cf8eb15620cca8f8be31e778c6d90034a31578b37396821bc45b')
assert freeze['author_checks']==43 and all(freeze[k]is False for k in ('compiler_launch_authorized','execution_authorization','proof_acceptance','full_port_complete'))
planpath=C/'persistent-string-promotion-launcher-candidate-v12.json';plan=doc(planpath,'23e6b1b3ca3450ba76c289eac30a9ed2038f59e538bc118dc6ad471b03514d76')
assert plan['schema']=='persistent_string_promotion_recovery_source_plan_v12'
assert plan['source_inputs']==manifest['declared_physical_source_inputs'] and len(plan['source_inputs'])==834 and len(plan['actual_anchors'])==18 and all(v is None for v in plan['actual_anchors'].values())
assert all(plan[k]is False for k in ('ready','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'))
for p,h in plan['source_inputs'].items():read(p,h)
gpath=E/'run-persistent-string-promotion-guard-v12.py';opath=E/'launch-persistent-string-promotion-actual-v12.py'
guard=read(gpath,'0e19b3665e8c2aa3e6b050321dd0fd6f215cda582794e309c407abacd92ab3a5').decode()
outer=read(opath,'1aee4d3e8ea081d71394db80b5a08da43dd9acf8cb6655990eedb6ee4c70d76d').decode()
oldguard=read(E/'run-persistent-string-promotion-guard-v11.py','582ff6cf0e2640a768235bcdf5d9d195dd2ade43137f37b171c7c50737aa58ea').decode()
oldouter=read(E/'launch-persistent-string-promotion-actual-v11.py','f9cf4cf01a45b497a28a1de88deb114c8fd54e7895e44c3c75fe40c8ad266152').decode()
for old,new,allowed in [(oldguard,guard,{'v7_source_authority','main_v7'}),(oldouter,outer,{'preflight_v7','main_v7'})]:
    a,b=defs(old),defs(new);assert set(a)<=set(b);assert {n for n in a if shape(a[n])!=shape(b[n])}==allowed
    for n in a:
        if n not in allowed:assert ast.get_source_segment(old,a[n])==ast.get_source_segment(new,b[n]),n
old_save=ast.get_source_segment(oldouter,defs(oldouter)['v11_save'])
assert old_save.replace('v11_save','v12_save').replace('V11_OUT','V12_OUT')==ast.get_source_segment(outer,defs(outer)['v12_save'])
migration=read(H/'source_migration.py','520c1f0bd857c175ce05ad1edb3e0018a0fdda50c9745643e4525d815a9fa9b0').decode()
helper=read(H/'recovery_operational_v12.py','552cabb66ce15b6aae177f29bbdc076f5f1829b63d66a2de5614320be85c9fd8').decode()
oldmigration=read(E/'persistent-string-promotion-recovery-gate-source-v11/source_migration.py','acd8f18fc7a561196bc0b4eec6b6198732d0200230f62afc998695c94ff7417f').decode();assert migration.startswith(oldmigration)
oldhelper=read(E/'persistent-string-promotion-recovery-gate-source-v11/recovery_operational_v11.py','df8bb6ce5aeab71a49c9ce675f7655a7e1bf6d791cb016cecddc7298585d56b1').decode();a,b=defs(oldhelper),defs(helper)
allowed={'Inputs','v10_historical_checked_map','later_history','validate'}
assert set(a)<=set(b) and {n for n in a if shape(a[n])!=shape(b[n])}==allowed
for n in a:
    if n not in allowed:assert ast.get_source_segment(oldhelper,a[n])==ast.get_source_segment(helper,b[n]),n
design=doc(C/'persistent-string-promotion-v12-count-adjustment-independent-design-review-v1.json','8e39453415c1c902a895ad9daa618c7d057d1b294d71e7fb4cc2a22b9b1cebdc')
assert design['count_adjustment_design_review_passed']is True and design['final_v12_mat7_source_review_passed']is False
proposed=design['helper_proposed_class'];assert ast.get_source_segment(helper,b['Inputs']).encode()==read(proposed['path'],proposed['sha256'])
assert {'v12_direct42707_raw_closure','v12_direct_diagnostic','v12_history_scope','v12_receipt_exit'}<=set(b)
assert 'v12_direct42707_raw_closure(inputs,spec,receipt,collection,observation,legacy,history)' in ast.get_source_segment(helper,b['v12_direct_diagnostic'])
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
recipe=doc(plan['current_recipe']['path'],plan['current_recipe']['sha256']);assert plan['current_recipe']['sha256']=='183ed42735688f875bb58e58bc84b6473ce6462b536bc7f2eed061658be8d1f2'
assert plan['command_argv']==recipe['command_argv'] and plan['resource_contract']==recipe['resource_contract'] and plan['expected_reuse']==577 and plan['expected_fresh']==117
assert recipe['baseline_partial_result']['sha256']=='66f46c735d8d13b1565851f8d26a5ce6fa25e976f2dcf450d5b5e37cc2102ec3'
deps=doc(recipe['plan']['path'],recipe['plan']['sha256']);pins=doc(recipe['pins']['path'],recipe['pins']['sha256'])
assert len(deps['modules'])==len(deps['order'])==len(pins)==plan['source_modules']==694 and sum(len(x['imports'])for x in deps['modules'].values())==plan['import_edges']==6675
assert pins['AguaLArenaPoolCopy0']=='809b35b51e020483aad9ac3974c2cc761ea264c09a866a567f3e13945f9c0617' and pins['AguaLArenaPoolCopy0Loop']=='9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6'
for name,row in deps['modules'].items():assert row['sha256']==pins[name];read(R/row['path'],row['sha256'])
assert all(recipe[k]is False for k in ('failed_v4_generation_reusable_or_accepted','failed_v5_generation_reusable_or_accepted','failed_v6_generation_reusable_or_accepted'))
matref=freeze['materializer_draft'];mat=read(matref['path'],matref['sha256']).decode();sources=ast.literal_eval(assignments(mat)['SOURCES'])
assert matref['sha256']=='86f3205b69b20acaf9192bd951cdb3feacf04a1242c12dd1602597176daa04f7'
assert sources['source_root'][1]is sources['source_peer'][1]is None
assert sources['source_root'][0]==str(C/'persistent-string-promotion-recovery-root-source-review-v12.json') and sources['source_peer'][0]==str(peerpath)
memory=design['materializer_proposed_class'];assert ast.get_source_segment(mat,defs(mat)['Memory']).encode()==read(memory['path'],memory['sha256'])
finalizer=freeze['materializer_finalizer'];read(finalizer['path'],finalizer['sha256'])
read(Path(__file__).resolve())
record={'schema':'persistent_string_promotion_recovery_root_source_review_v12','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_review_passed':True,'blocking_findings':[],'checked_files':dict(sorted(checked.items())),'independent_source_review':{'path':str(peerpath),'sha256':sys.argv[2]},'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=C/'persistent-string-promotion-recovery-root-source-review-v12.json'
with p.open('x')as f:json.dump(record,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'root_source_review':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'checked_files':len(checked),'actual_source_modules_hashed':694,'materializer_final_pins_pending':True,'execution_authorization':False,'full_port_complete':False},sort_keys=True))
