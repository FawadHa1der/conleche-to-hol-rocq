"""Independent review of the post-helper generator/fragment, not the writer source authored by this reviewer."""
import ast,copy,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-gate-materialization-root-post-source-v6';O=Path(__file__).parent
checked={};checks=[]
def read(p,h=None):
 p=Path(p);b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or h==d,(str(p),d,h);checked[str(p)]=d;return b
def check(n,v):
 if not v:raise ValueError(n)
 checks.append(n)
def reject(n,fn):
 try:fn()
 except ValueError:checks.append(n)
 else:raise ValueError('unexpected acceptance: '+n)
def need(v,m):
 if not v:raise ValueError(m)
def same(a,b):return json.dumps(a,sort_keys=True,separators=(',',':'),allow_nan=False)==json.dumps(b,sort_keys=True,separators=(',',':'),allow_nan=False)
builder_path=H/'build-source.py';builder_raw=read(builder_path,'6ddc70f9742bb83a62487e05347dd30bdd8cfffdf6bc16b5149e620fd70e2c3f')
b={'__name__':'_independent_pure_post_generator','__file__':str(builder_path)};exec(compile(builder_raw,str(builder_path),'exec'),b)
fragment=read(H/'current_base.py','d857beec77ce2bee54cfc9c8b17ca90472a374f8b994472439e16f2f2bb5cc5c').decode()
migration=read(*b['MIGRATION']);oldmigration=read(E/'persistent-string-promotion-recovery-gate-source-v10/source_migration.py','54e6e9cfcd1ad403185e9bf238d5f5e919f1e5712b513945e311672dce9aecd5')
check('whole V10 migration remains exact V11 prefix',migration.startswith(oldmigration))
def defs(raw):return {n.name:n for n in ast.parse(raw).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
md,od=defs(migration),defs(oldmigration)
check('current-plan V10 original AST unchanged',ast.dump(md['v10_current_plan'])==ast.dump(od['v10_current_plan']))
fn=copy.deepcopy(md['v10_current_plan']);old_schema='persistent_string_promotion_v5_recovery_source_plan_v1';new_schema='persistent_string_promotion_v6_recovery_source_plan_v1'
targets=[n for n in ast.walk(fn)if isinstance(n,ast.Constant)and n.value==old_schema]
check('one old schema literal',len(targets)==1)
compares=[n for n in ast.walk(fn)if isinstance(n,ast.Compare)and ast.unparse(n.left)=="recipe['schema']" and len(n.ops)==1 and isinstance(n.ops[0],ast.Eq)and n.comparators==targets]
check('schema target is exact recipe equality',len(compares)==1)
targets[0].value=new_schema
normalized=copy.deepcopy(md['v11_current_plan']);normalized.name='v10_current_plan'
for n in ast.walk(normalized):
 if isinstance(n,ast.Constant)and n.value=='V11 fixed V6 recipe':n.value='V10 fixed V5 recipe'
 if isinstance(n,ast.Constant)and n.value=='V11 preserved producer/origin/resources':n.value='V10 preserved producer/origin/resources'
check('single schema specialization equals V11 projection modulo diagnostics/name',ast.dump(fn)==ast.dump(normalized))
functions={'require':need,'same_json':same};exec(compile(ast.Module(body=[copy.deepcopy(md['v10_current_plan']),copy.deepcopy(md['v11_current_plan'])],type_ignores=[]),'<two pinned pure projection functions>','exec'),functions)
f={'ast':ast,'need':need,'ref':lambda p,h:{'path':str(p),'sha256':h},'E':E,'same':same};exec(compile(fragment,'<reviewed current-base fragment>','exec'),f)
source_ref={'path':str(b['MIGRATION'][0]),'sha256':b['MIGRATION'][1]}
class FictionalReader:
 def __init__(self,recipe,recipe_ref):self.recipe=copy.deepcopy(recipe);self.recipe_ref=recipe_ref;self.calls=[]
 def raw(self,value):need(value==source_ref,'exact source descriptor');self.calls.append(('source',copy.deepcopy(value)));return migration
 def doc(self,value):need(value==self.recipe_ref,'exact current recipe descriptor');self.calls.append(('recipe',copy.deepcopy(value)));return copy.deepcopy(self.recipe)
def matref(key):need(key=='source_migration','only source migration requested');return copy.deepcopy(source_ref)
mat={'ref':matref}
def ref(label):return {'path':'/owned-fictional/'+label,'sha256':hashlib.sha256(label.encode()).hexdigest()}
current_keys={'recipe','concrete_recipe','command_argv','expected_request_sha256','build','outer_log','outer_evidence'}
def sample(index):
 origin=ref('origin-'+str(index));cert=ref('cert-'+str(index));resource={'compile':300,'rss':4*2**30,'reserve':7*2**30,'sentinel':[index,{'nested':True}]}
 historical={key:['old',index,key]for key in current_keys};historical.update(resource_contract=resource,driver_sha256=origin['sha256'],partial_certificate_sha256=cert['sha256'],expected_reuse=577,expected_fresh=117,predecessor={'record':ref('predecessor-'+str(index)),'raw_exit':-15},unrelated={'nested':[index,None,False]},proof_acceptance=False,full_port_complete=False)
 def make(version):
  label='v'+str(version)+'-'+str(index);r={'schema':'persistent_string_promotion_v'+str(version)+'_recovery_source_plan_v1','concrete_recipe':ref(label+'-concrete'),'command_argv':['producer',label],'expected_request':ref(label+'-request'),'destinations':{'build':'/owned-fictional/'+label+'-build','log':'/owned-fictional/'+label+'-log','outer_evidence':'/owned-fictional/'+label+'-evidence'},'resource_contract':copy.deepcopy(resource),'producer':origin,'baseline_partial_result':cert,'expected_reuse':577,'expected_fresh':117};p={'recipe':ref(label+'-recipe'),'current_recipe':ref(label+'-recipe')};return p,r
 return historical,*make(5),*make(6)
for i in range(24):
 historical,p5,r5,p6,r6=sample(i);before=copy.deepcopy((historical,p5,r5,p6,r6));reader=FictionalReader(r6,p6['current_recipe'])
 v5=functions['v10_current_plan'](historical,p5,r5);composed=functions['v11_current_plan'](v5,p6,r6);direct=f['current_base'](reader,mat,p6,historical)
 check('composed V5 then V6 equals direct V6 fixture'+str(i),same(composed,direct))
 check('only seven current keys overwritten fixture'+str(i),{k for k in direct if direct[k]!=historical[k]}==current_keys)
 check('inputs and predecessor frame untouched fixture'+str(i),(historical,p5,r5,p6,r6)==before and all(direct[k]==historical[k]for k in historical if k not in current_keys))
 check('only exact source and recipe metadata reads fixture'+str(i),reader.calls==[('source',source_ref),('recipe',p6['current_recipe'])])
historical,p5,r5,p6,r6=sample(50)
for key in ('resource_contract','driver_sha256','partial_certificate_sha256','expected_reuse','expected_fresh'):
 bad=copy.deepcopy(historical);bad[key]='different'
 reject('reject historical invariant '+key,lambda bad=bad:f['current_base'](FictionalReader(r6,p6['current_recipe']),mat,p6,bad))
for key in ('resource_contract','producer','baseline_partial_result','expected_reuse','expected_fresh'):
 bad=copy.deepcopy(r6);bad[key]=ref('wrong')if key in ('producer','baseline_partial_result')else 'different'
 reject('reject current invariant '+key,lambda bad=bad:f['current_base'](FictionalReader(bad,p6['current_recipe']),mat,p6,historical))
for schema in (old_schema,'persistent_string_promotion_v7_recovery_source_plan_v1',True,None):
 bad=copy.deepcopy(r6);bad['schema']=schema
 reject('reject wrong current schema '+str(schema),lambda bad=bad:f['current_base'](FictionalReader(bad,p6['current_recipe']),mat,p6,historical))
bad=copy.deepcopy(p6);bad['recipe']=ref('wrong');reject('reject recovery/current recipe alias mismatch',lambda:f['current_base'](FictionalReader(r6,p6['current_recipe']),mat,bad,historical))
reject('reject different migration digest',lambda:f['current_base'](FictionalReader(r6,p6['current_recipe']),{'ref':lambda _:dict(source_ref,sha256='0'*64)},p6,historical))
baselines={name:read(b['OLD']/name,h)for name,h in b['BASELINES'].items()};template=json.loads(read(H/'parameters.template.json'))
reject('unresolved post descriptors refuse generation',lambda:b['render_post'](template,baselines,fragment));reject('unresolved issue acceptance refuses generation',lambda:b['render_issue'](template,baselines))
fictional=copy.deepcopy(template)
for key,path in b['PATHS'].items():fictional['descriptors'][key]={'path':str(path),'sha256':hashlib.sha256(('fixture-'+key).encode()).hexdigest()}
files,report=b['render_post'](fictional,baselines,fragment);issues,ir=b['render_issue'](fictional,baselines)
old=baselines['review-writer.py'].decode();new=files['review-writer.py'].decode();olddefs,newdefs=defs(old),defs(new)
check('same26 post definitions',set(olddefs)==set(newdefs)and len(olddefs)==26)
for k in sorted(olddefs):
 if k!='current_base':check('byte-identical post definition '+k,ast.get_source_segment(old,olddefs[k])==ast.get_source_segment(new,newdefs[k]))
check('exact fragment substituted',ast.get_source_segment(new,newdefs['current_base'])==fragment.rstrip())
check('exact ten allowed post assignment changes',set(report['changed_module_assignments'])=={'H','SELF','OUT','ACCEPTANCE','COLLECTION','WRITER','WRITER_REVIEW','COMMAND','GUARD_COMMAND','TERMINAL'})
def rest(raw):
 return [ast.dump(n)for n in ast.parse(raw).body if not(isinstance(n,ast.FunctionDef)and n.name=='current_base')and not(isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in report['changed_module_assignments'])]
check('every other module AST node unchanged',rest(old)==rest(new))
ot=json.loads(baselines['post-command-template.json']);nt=json.loads(files['post-command-template.json']);renorm=copy.deepcopy(nt);renorm['argv'][5:8]=ot['argv'][5:8]
check('tenargv template changed only5/6/7',len(nt['argv'])==10 and renorm==ot)
check('source digest duplicated exactly and two late args null',nt['argv'][6]==nt['argv'][7]==hashlib.sha256(files['review-writer.py']).hexdigest()and nt['argv'][-2:]==[None,None])
check('post loader and all authority fields untouched',nt['argv'][:5]==ot['argv'][:5]and nt['execution_authorization']is False and nt['actual_acceptance']is None and nt['actual_collection']is None)
issue=issues['issue-request.py'].decode();inverse=issue
for row in reversed(ir['literal_substitutions']):
 need(inverse.count(row['new'])==row['count'],'inverse issue literal count');inverse=inverse.replace(row['new'],row['old'])
check('entire issue source inverse exact',inverse.encode()==baselines['issue-request.py'])
for key in ('writer','writer_review','command','guard_command','terminal'):
 bad=copy.deepcopy(fictional);bad['descriptors'][key]=None;reject('missing descriptor blocks post '+key,lambda bad=bad:b['render_post'](bad,baselines,fragment))
for key in ('root_request','preparation_acceptance'):
 bad=copy.deepcopy(fictional);bad['descriptors'][key]=None;reject('missing descriptor blocks issue '+key,lambda bad=bad:b['render_issue'](bad,baselines))
read(Path(__file__))
result={'schema':'promotion_v6_root_post_generator_independent_review_v1','reviewer':'held_draft_independent','review_scope':'Independent review of parent-authored root-post helper generator/current_base fragment only. This reviewer authored writerV3; this record does not independently review writerV3.','generator_source_review_passed':True,'production_post_candidate_review_passed':False,'blocking_findings':[],'check_count':len(checks),'checks':checks,'checked_files':checked,'semantic_basis':'Both projections shallow-copy the historical base and overwrite exactly the same seven current fields. Their producer/certificate/resources/577/117 invariants are unchanged by that overwrite. Therefore the valid V6 projection after the valid V5 projection equals the direct V6 projection, preserving all predecessor and unrelated fields. Only one recipe schema equality literal is specialized in the exact pinned V10 function.','actual_runtime_inputs_or_proof_payloads_read':False,'actual_source_files_generated':False,'actual_issue_writer_post_guard_prepare_scan_executed':False,'author_writer_v3_independently_reviewed_here':False,'future_requirements':['Generate concrete post source only with the real writer root-review digest.','Issue-request source additionally requires actual completed preparation acceptance.','Review the generated helper/templates and exact future source inputs before any actual post execution.'],'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
p=O/'review.json'
with p.open('x')as stream:json.dump(result,stream,indent=2,sort_keys=True);stream.write('\n')
print(json.dumps({'review':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'checks':len(checks),'generator_source_review_passed':True,'production_post_candidate_review_passed':False,'full_port_complete':False}))
