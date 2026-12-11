"""Root exact V13 combined source review. No preparation, scan, gate or proof execution."""
import ast,datetime,hashlib,json,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-recovery-gate-source-v13';checked={}
def read(p,h=None):
 p=Path(p);s=p.lstat()
 assert p.is_absolute() and p.resolve(strict=True)==p and stat.S_ISREG(s.st_mode) and s.st_nlink==1,str(p)
 assert s.st_size<=32*2**20,str(p)
 b=p.read_bytes();a=p.lstat()
 assert all(getattr(s,k)==getattr(a,k)for k in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns')),str(p)
 d=hashlib.sha256(b).hexdigest();assert h is None or h==d,(str(p),d,h)
 assert str(p)not in checked or checked[str(p)]==d
 checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(read(p,h))
def desc(v):return read(v['path'],v['sha256'])
def defs(s):return {n.name:n for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def assignments(s):return {n.targets[0].id:n.value for n in ast.parse(s).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
def shape(n):return ast.dump(n,include_attributes=False)
def conserved(old,new,allowed):
 a,b=defs(old),defs(new);assert set(a)<=set(b)
 assert {n for n in a if shape(a[n])!=shape(b[n])}==allowed
 for n in set(a)-allowed:assert ast.get_source_segment(old,a[n])==ast.get_source_segment(new,b[n]),n
 return a,b
assert sys.flags.isolated and sys.dont_write_bytecode and sys.flags.optimize==0
assert len(sys.argv)==3
peerpath=Path(sys.argv[1]);assert peerpath==C/'persistent-string-promotion-recovery-independent-source-review-v13.json'
assert len(sys.argv[2])==64 and all(x in '0123456789abcdef'for x in sys.argv[2])
peer=doc(peerpath,sys.argv[2])
assert peer['schema']=='persistent_string_promotion_recovery_independent_source_review_v13'
assert type(peer['reviewer'])is str and peer['reviewer'].strip() and peer['reviewer']!='root'
assert peer['source_review_passed']is True and peer['blocking_findings']==[]
assert all(peer[k]is False for k in ('execution_authorization','proof_acceptance','full_port_complete'))
for p,h in peer['checked_files'].items():read(p,h)
manifest=doc(H/'manifest.json','8e046df926f9bad2cb0a47daee06392824625ac37a510417c16d1f14d591f289')
assert manifest['file_count']==len(manifest['files'])==197
for p,h in manifest['files'].items():read(p,h)
freeze=doc(H/'freeze.json','ace9eabe095b8e88112b8b04ed9bfea1033552f2338b3ea7cfc738f3ae53f5d6')
assert freeze['manifest']=={'path':str(H/'manifest.json'),'sha256':checked[str(H/'manifest.json')]}
assert all(freeze[k]is False for k in ('execution_authorization','proof_acceptance','full_port_complete'))
for value in manifest['outputs'].values():desc(value)
context=manifest['materializer_context']
for value in context.values():desc(value)
planpath=C/'persistent-string-promotion-launcher-candidate-v13.json'
plan=doc(planpath,'0b5b53e90042105894db501fe680c4f648dcb22995915644aafa3b655182e498')
assert plan['schema']=='persistent_string_promotion_recovery_source_plan_v13'
assert plan['source_inputs']==manifest['declared_physical_source_inputs'] and len(plan['source_inputs'])==892
assert len(plan['actual_anchors'])==18 and all(v is None for v in plan['actual_anchors'].values())
assert all(plan[k]is False for k in ('ready','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'))
for p,h in plan['source_inputs'].items():read(p,h)
gpath=E/'run-persistent-string-promotion-guard-v13.py';opath=E/'launch-persistent-string-promotion-actual-v13.py'
guard=read(gpath,'582b357bbee221320917326624de9dd4eefdd2319884935e653c819343e589f1').decode()
outer=read(opath,'ae8e2d2d2c0b3c24b97c331fddda7179f664b712fc6a6111a2d39663a5d0f330').decode()
oldguard=read(E/'run-persistent-string-promotion-guard-v12.py','0e19b3665e8c2aa3e6b050321dd0fd6f215cda582794e309c407abacd92ab3a5').decode()
oldouter=read(E/'launch-persistent-string-promotion-actual-v12.py','1aee4d3e8ea081d71394db80b5a08da43dd9acf8cb6655990eedb6ee4c70d76d').decode()
conserved(oldguard,guard,{'v7_source_authority','main_v7'})
conserved(oldouter,outer,{'preflight_v7','main_v7'})
assert ast.get_source_segment(oldouter,defs(oldouter)['v12_save']).replace('v12_save','v13_save').replace('V12_OUT','V13_OUT')==ast.get_source_segment(outer,defs(outer)['v13_save'])
migration=read(H/'source_migration.py','b62997ab33ec7ed605cad3a560cb333ec1b6e4e6e6c0c6688e4acdcbfd46f3ed').decode()
oldmigration=read(E/'persistent-string-promotion-recovery-gate-source-v12/source_migration.py','520c1f0bd857c175ce05ad1edb3e0018a0fdda50c9745643e4525d815a9fa9b0').decode()
assert migration.startswith(oldmigration)
mt=ast.parse(migration);mn=[n for n in mt.body if isinstance(n,(ast.Assign,ast.FunctionDef,ast.ClassDef))]
names=set(defs(migration));constants=set(assignments(migration))
for s in (guard,outer):
 selected=[n for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))and n.name in names or isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in constants]
 assert [shape(n)for n in selected]==[shape(n)for n in mn]
ga,oa=assignments(guard),assignments(outer)
assert ast.literal_eval(ga['V7_PLAN_SHA'])==checked[str(planpath)] and ast.literal_eval(ga['V7_OUTER_SHA'])==checked[str(opath)]
assert ast.literal_eval(oa['V7_PLAN_SHA'])==checked[str(planpath)]
for n,h in ast.literal_eval(ga['HELPERS']).items():read(C/(n+'.py'),h)
assert ast.literal_eval(ga['V7_MODULES'])==plan['modules']
for value in plan['modules'].values():desc(value)
recipe=json.loads(desc(plan['current_recipe']))
assert plan['current_recipe']['sha256']=='5c01f09e1a6e11931e67ee7fe826d4034ab3117aa3b4d54bd9eb629306b85e0b'
assert plan['command_argv']==recipe['command_argv'] and plan['resource_contract']==recipe['resource_contract']
assert plan['expected_reuse']==577 and plan['expected_fresh']==117
assert len(recipe['actual_anchors'])==11 and all(v is None for v in recipe['actual_anchors'].values())
assert recipe['baseline_partial_result']['sha256']=='66f46c735d8d13b1565851f8d26a5ce6fa25e976f2dcf450d5b5e37cc2102ec3'
deps=json.loads(desc(recipe['plan']));pins=json.loads(desc(recipe['pins']))
assert len(deps['modules'])==len(deps['order'])==len(pins)==plan['source_modules']==694
assert sum(len(x['imports'])for x in deps['modules'].values())==plan['import_edges']==6675
assert pins['AguaLArenaNameStringPromotionPreparation']=='ce2fa82a44048cf90fb3a6ce463321bcea5db737f8f5c8d7e570c7a67afae4d7'
for name,row in deps['modules'].items():assert row['sha256']==pins[name];read(R/row['path'],row['sha256'])
assert all(recipe[k]is False for k in ('failed_v4_generation_reusable_or_accepted','failed_v5_generation_reusable_or_accepted','failed_v6_generation_reusable_or_accepted','failed_v7_generation_reusable_or_accepted','diagnostic_artifacts_reusable_or_accepted'))
helper=read(H/'recovery_operational_v13.py','e9c7341963134cadde79b32db7d5b793f3361e2fae1c294004fe6cdbad8db588').decode()
helperdefs=defs(helper)
assert hashlib.sha256(ast.get_source_segment(helper,helperdefs['Inputs']).encode()).hexdigest()=='33c911be02b81f3fddd44e2e378bdeb5d30ad7778895519ce99a401b48804f23'
for value in manifest['component_reviews'].values():
 d=json.loads(desc(value));assert d['source_review_passed']is True and d['proof_acceptance']is d['full_port_complete']is False
matref=context['materializer_draft'];assert matref['sha256']=='d669d66b941f382a4a1c915b7e4c42ea4bbbabec5d51121fa3b25e31db514eae'
mat=desc(matref).decode();sources=ast.literal_eval(assignments(mat)['SOURCES']);md=defs(mat)
assert [k for k,v in sources.items()if v[1]is None]==['source_root','source_peer']
assert sources['source_root'][0]==str(C/'persistent-string-promotion-recovery-root-source-review-v13.json') and sources['source_peer'][0]==str(peerpath)
for key,context_key in (('prepared_context','prepared_context_source'),('prepared_context_root','prepared_context_root'),('prepared_context_peer','prepared_context_peer')):
 assert sources[key]==(context[context_key]['path'],context[context_key]['sha256'])
 assert peer['checked_files'].get(context[context_key]['path'])==context[context_key]['sha256']
assert peer['checked_files'].get(matref['path'])==matref['sha256']
oldmat=read(E/'persistent-string-promotion-boundary-builder-source-v7/materialize_boundary.py','428479310665bb196248277517a1f689094603b645132fd2056188c3db226f2d').decode()
_,mdefs=conserved(oldmat,mat,{'bind_audit_outputs','materialize','portable_decoder_job','prepare','retained_pure_functions','source_closure'})
assert set(mdefs)-set(defs(oldmat))=={'seal_prepared_context','reuse_prepared_context'}
ctx=desc(context['prepared_context_source']).decode()
for name in ('seal_prepared_context','reuse_prepared_context'):
 assert ast.get_source_segment(mat,md[name])==ast.get_source_segment(ctx,defs(ctx)[name])
prepare=ast.get_source_segment(mat,md['prepare']);materialize=ast.get_source_segment(mat,md['materialize'])
assert prepare.index('history_ref=memory.add_history(history)')<prepare.index("inputs=h['Inputs']")<prepare.index("representation_provider=h['new_representation_provider']")
assert "return seal_prepared_context(binding,buffers,(result,memory,checked,legacy,plan,base,previous))"in prepare
assert "else:prepared_context=reuse_prepared_context(binding,buffers,prepared_context)"in materialize
assert prepare.count('representation_provider.finish_phase()')==1 and '.summary('not in mat
assert "OUTPUT = E+'/persistent-string-promotion-boundary-bindings-v10'"in mat
assert context['materializer_finalizer']['sha256']=='b1f2a3ca5e0cac7dedef0e9f03599724926a019ecb82149fba8f9a9264801093'
desc(context['materializer_finalizer'])
read(Path(__file__).resolve())
record={'schema':'persistent_string_promotion_recovery_root_source_review_v13','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_review_passed':True,'blocking_findings':[],'checked_files':dict(sorted(checked.items())),'independent_source_review':{'path':str(peerpath),'sha256':sys.argv[2]},'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=C/'persistent-string-promotion-recovery-root-source-review-v13.json'
with p.open('x')as f:json.dump(record,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'root_source_review':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'checked_files':len(checked),'actual_source_modules_hashed':694,'materializer_final_pins_pending':True,'actual_runtime_performed':False,'execution_authorization':False,'full_port_complete':False},sort_keys=True))
