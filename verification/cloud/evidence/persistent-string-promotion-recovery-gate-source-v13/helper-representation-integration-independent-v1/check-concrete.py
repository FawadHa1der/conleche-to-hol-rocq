"""Independent concrete helper component check; no runtime/provider entrypoints."""
import ast,hashlib,json,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');H=R/'verification/cloud/evidence/persistent-string-promotion-recovery-gate-source-v13';A=H/'helper-representation-integration-v1';HERE=Path(__file__).parent
checked={};checks=[]
def raw(p,expected=None):
 p=Path(p);assert p.is_relative_to(R/'verification/cloud')and p.suffix in ('.py','.json','.md','.txt','.v');s=p.lstat();assert stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*2**20 and p.resolve(strict=True)==p
 b=p.read_bytes();after=p.lstat();assert all(getattr(s,k)==getattr(after,k)for k in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'))
 digest=hashlib.sha256(b).hexdigest();assert expected is None or digest==expected,(str(p),digest);checked[str(p)]=digest;return b
def doc(p,h=None):return json.loads(raw(p,h))
def check(name,value):assert value,name;checks.append(name)
def defs(s):
 nodes=[n for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))];assert len(nodes)==len({n.name for n in nodes});return {n.name:ast.get_source_segment(s,n)for n in nodes}
def calls(s,name):return [n for n in ast.walk(ast.parse(s))if isinstance(n,ast.Call)and isinstance(n.func,ast.Attribute)and n.func.attr==name]
manifest=doc(A/'source-manifest.json','3ba7abf1984c9073e8249ce966c78e4b1585ec6c1ed4e5e104562e141de75608');freeze=doc(A/'source-freeze.json','2709bd59993a74eb70cba4c3517860074144b306ffb1cf419768c8711d7510bb')
for p,h in manifest['files'].items():raw(p,h)
check('all32 frozen helper source/metadata pins rehashed',len(manifest['files'])==freeze['file_count']==32)
check('helper freeze and manifest select one concrete source',freeze['selected_source']==manifest['source']and freeze['manifest']=={'path':str(A/'source-manifest.json'),'sha256':checked[str(A/'source-manifest.json')]})
tool=doc(A/'freeze-tool-return.json','69a33821690641cba4e62e9829a3705ea7fe0f07601b187fb65e6cbca5995193')
check('source freeze actual terminal retained',tool['tool_result']['chunk_id']=='6cbbc3'and tool['tool_result']['exit_code']==0)
source=raw(A/'recovery_operational_v13.represented.py','e9c7341963134cadde79b32db7d5b793f3361e2fae1c294004fe6cdbad8db588').decode()
params=doc(A/'parameters.json','b6cc1a1be43a0164bc0c4111decd23153fadb9e9397c2f7154eb92b9f44461b8')
generation=doc(A/'source-generation.json','a10c755763861e78ec48f7898128f4e705c54180ba0c2a4011060d6dc410796d')
check('concrete source and parameters bound consistently',generation['source']==manifest['source']and generation['provider_sources']==manifest['provider_sources']==params)
baseline=raw(H/'routes/recovery_operational_v13.draft03.py','101d3facab7193a1fa7af0dd04b32071ffef27af36b83ad5dd56221698ea16b6').decode()
gp=A/'build-helper-v3.py';generator=raw(gp,'85736d6c5c4073d8cbb15d158b192b6ab040302cc07caf3b861a7dbd9ca4e6d7');ns={'__name__':'independent_concrete_helper_derivation','__file__':str(gp)};exec(compile(generator,str(gp),'exec'),ns)
derived,changed=ns['generate'](baseline,params)
check('concrete helper byte-exact reconstruction',derived==source)
old,new=defs(baseline),defs(source);expected={'bundle_checks','later_history','v13_failed_job_controls','v13_generation7_template_argv','v13_generation7_preservation_receipt','v13_generation7_collected_pair','validate'}
check('exact seven definition changes',set(changed)==expected=={n for n in old if old[n]!=new[n]})
check('all52 other definitions byte-identical',sum(old[n]==new[n]for n in old)==52)
check('exact two additions',set(new)-set(old)=={'new_representation_provider','v13_representation_checked_map'})
check('physical Inputs33c911 unchanged',old['Inputs']==new['Inputs']and hashlib.sha256(new['Inputs'].encode()).hexdigest()=='33c911be02b81f3fddd44e2e378bdeb5d30ad7778895519ce99a401b48804f23')
check('current physical selector unchanged',old['v10_historical_checked_map']==new['v10_historical_checked_map'])
assign=lambda s:[ast.dump(n,include_attributes=False)for n in ast.parse(s).body if isinstance(n,(ast.Assign,ast.AnnAssign))]
check('inherited assignments unchanged',assign(source)[:len(assign(baseline))]==assign(baseline))
module_access=lambda s:sorted(ast.dump(n,include_attributes=False)for n in ast.walk(ast.parse(s))if isinstance(n,ast.Subscript)and isinstance(n.value,ast.Name)and n.value.id=='modules')
check('existing four-module frame accesses unchanged',module_access(source)==module_access(baseline))
provider=raw(params['provider']['path'],params['provider']['sha256']).decode();policy=doc(params['policy']['path'],params['policy']['sha256']);raw(params['verifier']['path'],params['verifier']['sha256'])
assigns={n.targets[0].id:n.value for n in ast.parse(provider).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
check('selected provider static cross-pins agree',ast.literal_eval(assigns['POLICY_PATH'])==params['policy']['path']and ast.literal_eval(assigns['POLICY_SHA'])==params['policy']['sha256']and ast.literal_eval(assigns['VERIFIER_SHA'])==params['verifier']['sha256'])
check('exact selected helper source descriptors',ast.literal_eval(next(n.value for n in ast.parse(source).body if isinstance(n,ast.Assign)and isinstance(n.targets[0],ast.Name)and n.targets[0].id=='V13_REPRESENTATION_SOURCES'))==params)
tags=set(policy['G7']['map_contexts']);found=[n.value for n in ast.walk(ast.parse(source))if isinstance(n,ast.Constant)and isinstance(n.value,str)and n.value in tags]
check('each of seven closed G7 tags appears once',len(tags)==7 and len(found)==7 and set(found)==tags)
check('one generic helper dispatcher opens only closed G7 map',len(calls(source,'open_g7_map'))==1 and len(calls(new['v13_representation_checked_map'],'open_g7_map'))==1)
check('one exact guard whole-map scope',len(calls(source,'open_whole_map'))==1 and len(calls(new['bundle_checks'],'open_whole_map'))==1 and "'helper.bundle_checks.guard_validate_peer'"in new['bundle_checks'])
check('one exact fixed post replay and unchanged result equality',len(calls(source,'fixed_post_replay'))==1 and "need(same(checked,result),'complete actual post-validator result differs')"in new['bundle_checks'])
check('helper contributes exactly two identity assertion sites',len(calls(source,'assert_same_physical_map'))==2 and len(calls(new['new_representation_provider'],'assert_same_physical_map'))==len(calls(new['validate'],'assert_same_physical_map'))==1)
check('one phase begin finish and no direct summary',len(calls(source,'begin_phase'))==len(calls(source,'finish_phase'))==1 and not calls(source,'summary'))
check('factory attempt marked before every source read',new['new_representation_provider'].index('inputs._v13_representation_factory_started=True')<new['new_representation_provider'].index('source=inputs.raw('))
check('reused provider selects materializer phase without new module exec',"representation_phase='materializer.validate'"in new['validate']and not any(isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id in ('exec','compile')for n in ast.walk(ast.parse(new['validate']))))
design=doc(HERE/'design-checks-v3.json','50d5f305962511c3459b3c0192c8be15464883181358d22b95ba49eb9eb21844')
for p,h in design['checked_files'].items():raw(p,h)
check('49 independent pure fixture checks bind same selected generator',design['checks_passed']==49 and design['checked_files'][str(gp)]==checked[str(gp)])
for label in ('raw-source','compile','owner'):
 check('failed '+label+' retry fixture retained',any(label in n and 'retry' in n for n in design['checks']))
author=doc(A/'concrete-source-checks.json','c79c06d43b69f39746a8675f427356aa8c5f51abf3bf01c9d10f43341899e203')
check('author17 concrete checks inspected',author['checks_passed']==17 and author['source']==manifest['source'])
for value in (manifest,freeze,generation,author,design):check('no runtime or acceptance upgrade '+value['schema'],value['proof_acceptance']is False and value['full_port_complete']is False)
raw(Path(__file__))
result={'schema':'promotion_v13_helper_independent_concrete_component_details_v1','reviewer':'v11_history_boundary_peer','source':manifest['source'],'source_manifest':freeze['manifest'],'source_freeze':{'path':str(A/'source-freeze.json'),'sha256':checked[str(A/'source-freeze.json')]},'provider_sources':params,'checks_passed':len(checks),'checks':checks,'checked_files':checked,'prior_independent_pure_fixture_checks':49,'author_concrete_checks_inspected':17,'component_source_review_passed':True,'blocking_findings':[],'combined_guard_outer_plan_reviewed':False,'provider_implementation_independent_clearance_claimed_by_this_component':False,'real_provider_factory_or_archive_operation_executed':False,'current_payload_or_process_scan_performed':False,'scope':'Concrete helper component only: byte-exact derivation, unchanged physical Inputs and52 definitions, seven closed G7 map sites, exact HOL whole/post interfaces and retained owner/failure lifecycle. Provider implementation and final combined dispatch clearance are separate prerequisites. Only source/metadata and prior owned tiny fictional fixtures used.','execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
p=HERE/'concrete-review-details.json'
with p.open('x')as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'details':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'checks_passed':len(checks),'prior_fixture_checks':49,'checked_files':len(checked),'component_source_review_passed':True,'proof_acceptance':False,'full_port_complete':False}))
