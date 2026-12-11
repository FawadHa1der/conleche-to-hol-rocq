"""Independent in-memory reconstruction of emitted V13 combined source only."""
import ast,hashlib,json,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-recovery-gate-source-v13';A=H/'integration-represented-v1';HERE=Path(__file__).parent
checked={};checks=[]
GENERATED={Path('/workspace/.proof-native/linux-generated')/n for n in ('AguaCheckerSourceData.v','AguaCheckerSourcePart040.v','AguaCheckerSourcePart041.v')}
def raw(p,want=None):
 p=Path(p);assert (p.is_relative_to(R)or p in GENERATED)and p.suffix in ('.py','.json','.md','.txt','.v');s=p.lstat();assert p.resolve(strict=True)==p and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*2**20
 b=p.read_bytes();after=p.lstat();assert all(getattr(s,k)==getattr(after,k)for k in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'))
 d=hashlib.sha256(b).hexdigest();assert want is None or want==d,(str(p),want,d);assert str(p)not in checked or checked[str(p)]==d;checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(raw(p,h))
def check(n,v):assert v,n;checks.append(n)
def defs(s):
 nodes=[n for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))];assert len(nodes)==len({n.name for n in nodes});return {n.name:ast.get_source_segment(s,n)for n in nodes}
record=doc(A/'source-generation.json','4ed5b6f04b511edb984ace6a7cd09beaba8f4fe4c5b39b1abb163afbcea59f4c')
parameters=doc(A/'parameters.json','56f08a83e1d3aa3c06675ca5ca680dc33d1f970b789f10d7dc254ccc4bdf3d6b')
gpath=A/'build-combined-source.py';generator=raw(gpath,'037686a2b7331adb9a4567c6c44cc55ced0438caa9cf0f816b6327972b38e064').decode()
marker='for p in outputs:assert not p.exists(),str(p)'
check('exact source-only pre-write reconstruction boundary',generator.count(marker)==1)
prefix=generator.split(marker)[0]
check('prefix has no filesystem output calls',not any(isinstance(n,ast.Call)and isinstance(n.func,ast.Attribute)and n.func.attr in ('write','write_text','write_bytes','mkdir','unlink','rename','replace','open')for n in ast.walk(ast.parse(prefix))if isinstance(n,ast.Call)and isinstance(n.func,ast.Attribute)and n.func.attr!='replace'))
ns={'__name__':'independent_combined_reconstruction','__file__':str(gpath)};prior_argv=sys.argv
try:
 sys.argv=[str(gpath),str(A/'parameters.json')];exec(compile(prefix,str(gpath)+'#prewrite','exec'),ns)
finally:sys.argv=prior_argv
check('six exact emitted source artifacts',len(ns['outputs'])==6)
for p,b in ns['outputs'].items():check('byte-exact emitted '+p.name,raw(p)==b)
check('original finite generator observation map retained',record['checked_source_metadata']=={**ns['checked'],str(gpath):checked[str(gpath)]})
conservation=doc(A/'conservation.json','b51a5624322c0c24840fc378ce2789562d5b4fac15cbe503b71e110505d3283c');check('retained conservation equals independently reconstructed result',conservation==ns['conservation'])
for p,h in record['checked_source_metadata'].items():raw(p,h)
for name in ('plan','guard','outer','migration','helper'):
 r=record[name];check('declared '+name+' source digest matches emitted bytes',checked[r['path']]==r['sha256'])
plan=doc(record['plan']['path'],record['plan']['sha256']);recipe=doc(plan['current_recipe']['path'],plan['current_recipe']['sha256'])
check('all18 plan and11 recipe actual anchors remain null',len(plan['actual_anchors'])==18 and all(x is None for x in plan['actual_anchors'].values())and len(recipe['actual_anchors'])==11 and all(x is None for x in recipe['actual_anchors'].values()))
check('no source authority widened',all(plan[k]is False for k in ('ready','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete')))
check('producer command and complete resource contract unchanged from V8 recipe',plan['command_argv']==recipe['command_argv']and plan['resource_contract']==recipe['resource_contract'])
check('exact694 source/6675 edge/577original117fresh declaration',plan['source_modules']==694 and plan['import_edges']==6675 and plan['expected_reuse']==577 and plan['expected_fresh']==117)
check('helper copied exactly',raw(parameters['helper']['path'],parameters['helper']['sha256'])==raw(record['helper']['path'],record['helper']['sha256']))
check('migration copied exactly',raw(H/'migration/draft02/source_migration_v13.draft.py','b62997ab33ec7ed605cad3a560cb333ec1b6e4e6e6c0c6688e4acdcbfd46f3ed')==raw(record['migration']['path'],record['migration']['sha256']))
migration=raw(record['migration']['path']).decode();oldmigration=raw(E/'persistent-string-promotion-recovery-gate-source-v12/source_migration.py','520c1f0bd857c175ce05ad1edb3e0018a0fdda50c9745643e4525d815a9fa9b0').decode()
check('all V12 migration definitions retained byte-identically',migration.startswith(oldmigration)and all(defs(migration)[k]==v for k,v in defs(oldmigration).items()))
for label,oldsha in [('guard','0e19b3665e8c2aa3e6b050321dd0fd6f215cda582794e309c407abacd92ab3a5'),('outer','1aee4d3e8ea081d71394db80b5a08da43dd9acf8cb6655990eedb6ee4c70d76d')]:
 oldpath=E/('run-persistent-string-promotion-guard-v12.py'if label=='guard'else'launch-persistent-string-promotion-actual-v12.py')
 before=raw(oldpath,oldsha).decode();after=raw(record[label]['path'],record[label]['sha256']).decode()
 expected={'main_v7','v7_source_authority'}if label=='guard'else{'main_v7','preflight_v7'}
 check(label+' changes only two reviewed preexisting definitions',{k for k,v in defs(before).items()if defs(after).get(k)!=v}==expected)
 check(label+' embeds whole migration once',after.count(migration)==1)
 check(label+' preserved all resource, process and original ordinary-route helpers',all(defs(before)[k]==defs(after)[k]for k in defs(before)if k not in expected))
template=doc(H/'guard-command-template.json','21de5d2c2ec5d6204072cdc5fc67907f27ad7f4fca5f44b309d1e08297e69b11')
check('nine-argument guard template exact selected sources',len(template['argv'])==9 and template['argv'][5:7]==[record['guard']['path'],record['guard']['sha256']]and template['guard']==record['guard']and template['outer']==record['outer'])
check('fresh V10 gate path only at deferred template position',template['argv'][7]==str(E/'persistent-string-promotion-boundary-bindings-v10/root-one-shot-gate.json')and template['argv'][8]is None and template['actual_gate']is None and template['actual_command_request']is None)
representation=plan['historical_representation'];check('physical caps remain16k256MiB2GiB',representation['physical_file_limit']==16384 and representation['physical_leaf_byte_limit']==256*2**20 and representation['aggregate_byte_limit']==2*2**30)
check('exact two logical wholes excluded from physical source declarations',len(representation['logical_whole_refs'])==2 and not set(representation['logical_whole_refs'])&set(plan['source_inputs'])and representation['logical_evidence_obligations_removed']is False and representation['current_identity_claimed_for_represented_inputs']is False)
check('representation context binds separate component reviews',representation['source_clearance_context']==parameters and parameters['helper_peer']['path']!=str(C/'persistent-string-promotion-recovery-independent-source-review-v13.json'))
helper_peer=doc(parameters['helper_peer']['path'],parameters['helper_peer']['sha256']);provider_peer=doc(parameters['provider_peer']['path'],parameters['provider_peer']['sha256'])
check('helper component clearance exact concrete helper',helper_peer['source_review_passed']is True and helper_peer['blocking_findings']==[] and helper_peer['source']==parameters['helper'])
check('provider component clearance exact selected provider',provider_peer['source_review_passed']is True and provider_peer['provider_component_source_clearance']is True and provider_peer['selected_source']==representation['sources']['provider'])
check('component records do not claim runtime or combined clearance',all(v['execution_authorization']is False and v['proof_acceptance']is False and v['full_port_complete']is False for v in (helper_peer,provider_peer))and helper_peer['combined_guard_outer_plan_reviewed']is False and provider_peer['combined_integration_source_clearance']is False)
check('all892 explicit current source/metadata declarations physically hashed',len(plan['source_inputs'])==892)
for p,h in plan['source_inputs'].items():raw(p,h)
check('only three exact native generated source paths read',{Path(p)for p in checked if not Path(p).is_relative_to(R)}==GENERATED)
raw(Path(__file__))
result={'schema':'promotion_v13_combined_source_independent_reconstruction_v1','reviewer':'v11_history_boundary_peer','checks_passed':len(checks),'checks':checks,'checked_files':checked,'source_artifacts':{k:record[k]for k in ('plan','guard','outer','migration','helper')},'guard_template':{'path':str(H/'guard-command-template.json'),'sha256':checked[str(H/'guard-command-template.json')]},'physical_source_metadata_declarations_rehashed':892,'concrete_reconstruction_passed':True,'materializer_final_source_review_complete':False,'final_combined_clearance_issued':False,'scope':'In-memory generator prefix reconstruction and source/metadata hashing only. All892 plan source declarations including three exact generated.v files read; no proof objects, archive/native payload maps, process scans, preparation, compiler or kernel calls. Final combined clearance waits for MAT/prepared-context/finalizer source freeze.','execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=HERE/'combined-reconstruction.json'
with p.open('x')as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'report':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'checks_passed':len(checks),'checked_files':len(checked),'final_clearance_issued':False,'proof_acceptance':False,'full_port_complete':False}))
