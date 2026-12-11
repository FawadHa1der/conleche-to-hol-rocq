from pathlib import Path,PurePosixPath
import ast,copy,hashlib,json
E=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence');postpath=E/'persistent-string-promotion-gate-materialization-root-launch-v5/review-writer.py';migrationpath=E/'persistent-string-promotion-recovery-gate-source-v10/source_migration.py'
POST_SHA='401742d78cbdd037756d4cc14067377bd4619de675365d0caf5b844f000f99e4';MIG_SHA='54e6e9cfcd1ad403185e9bf238d5f5e919f1e5712b513945e311672dce9aecd5'
postraw=postpath.read_bytes();migration=migrationpath.read_bytes();assert hashlib.sha256(postraw).hexdigest()==POST_SHA;assert hashlib.sha256(migration).hexdigest()==MIG_SHA
tree=ast.parse(postraw);names={'need','ref','compact','same','current_base'};nodes=[n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name in names];assert {n.name for n in nodes}==names
ns={'ast':ast,'json':json,'E':PurePosixPath(str(E))};exec(compile(ast.Module(body=nodes,type_ignores=[]),'<selected pure post-helper functions>','exec'),ns)
cases=[]
def good(name,call):call();cases.append({'name':name,'expected':'pass','passed':True})
def bad(name,call):
 try:call()
 except (ValueError,KeyError,TypeError):cases.append({'name':name,'expected':'refusal','passed':True});return
 raise AssertionError('unexpected acceptance '+name)
def check(v,m):
 if not v:raise ValueError(m)
def enc(v):return (json.dumps(v,indent=2,sort_keys=True)+'\n').encode()
def sha(b):return hashlib.sha256(b).hexdigest()
MIG={'path':str(migrationpath),'sha256':MIG_SHA}
class Read:
 def __init__(self,recipe):self.recipe=enc(recipe);self.recipe_ref={'path':'/fictional/current-recipe.json','sha256':sha(self.recipe)};self.migration=migration;self.events=[]
 def raw(self,ref):
  self.events.append(('raw',copy.deepcopy(ref)))
  if ref==MIG:b=self.migration
  else:check(ref==self.recipe_ref,'fictional recipe reference');b=self.recipe
  check(sha(b)==ref['sha256'],'retained fictional/source hash mismatch');return b
 def doc(self,ref):self.events.append(('doc',copy.deepcopy(ref)));return json.loads(self.raw(ref))
def fixture():
 h={'recipe':{'path':'/fictional/old-recipe','sha256':'1'*64},'concrete_recipe':{'path':'/fictional/old-concrete','sha256':'2'*64},'command_argv':['old','argv'],'expected_request_sha256':'3'*64,'build':'/fictional/old-build','outer_log':'/fictional/old-log','outer_evidence':'/fictional/old-evidence','resource_contract':{'reserve_gib':7.0},'driver_sha256':'4'*64,'partial_certificate_sha256':'5'*64,'expected_reuse':577,'expected_fresh':117,'predecessors':{'history':'same object'},'unrelated':{'keep':True}}
 r={'schema':'persistent_string_promotion_v5_recovery_source_plan_v1','concrete_recipe':{'path':'/fictional/current-concrete','sha256':'6'*64},'command_argv':['current','argv'],'expected_request':{'path':'/fictional/current-request','sha256':'7'*64},'destinations':{'build':'/fictional/current-build','log':'/fictional/current-log','outer_evidence':'/fictional/current-evidence'},'resource_contract':copy.deepcopy(h['resource_contract']),'producer':{'sha256':'4'*64},'baseline_partial_result':{'sha256':'5'*64},'expected_reuse':577,'expected_fresh':117}
 read=Read(r);plan={'recipe':read.recipe_ref,'current_recipe':read.recipe_ref,'base_plan':{'path':'/fictional/historical-plan','sha256':'8'*64},'destinations':r['destinations']};mat={'ref':lambda name:copy.deepcopy(MIG)if name=='source_migration'else {'path':'/fictional/'+name,'sha256':'9'*64}}
 return read,mat,plan,h,r
FIELDS={'recipe','concrete_recipe','command_argv','expected_request_sha256','build','outer_log','outer_evidence'}
def invoke(mod=None):
 read,mat,plan,h,r=fixture();before=copy.deepcopy(h)
 if mod:mod(read,mat,plan,h,r)
 result=ns['current_base'](read,mat,plan,h)
 return result,read,mat,plan,h,r,before
def positive():
 base,read,mat,plan,h,r,before=invoke();check(h==before,'historical mutated');check(base is not h,'original plan returned')
 check({k for k in h if base[k]!=h[k]}==FIELDS,'not exact seven changes')
 check(base['predecessors']is h['predecessors']and base['unrelated']is h['unrelated'],'historical object identity lost')
 check(base['recipe']==plan['current_recipe']and base['command_argv']==r['command_argv']and base['expected_request_sha256']==r['expected_request']['sha256'],'current projection not applied')
 check(read.events==[('raw',MIG),('doc',read.recipe_ref),('raw',read.recipe_ref)],'source authentication and current recipe read order')
good('exact seven-field projection; history intact; source then recipe',positive)
for label,mod in [('wrong source path',lambda d:{**d,'path':'/fictional/substitute.py'}),('wrong source digest',lambda d:{**d,'sha256':'f'*64}),('extra source descriptor field',lambda d:{**d,'extra':True})]:
 def wrong(mod=mod):
  read,mat,plan,h,r=fixture();mat['ref']=lambda name:mod(copy.deepcopy(MIG))
  try:ns['current_base'](read,mat,plan,h)
  finally:check(not read.events,'wrong source reference was read')
 bad(label+' refused before any read',wrong)
bad('source bytes changed before AST compilation',lambda:invoke(lambda rd,*_:setattr(rd,'migration',migration+b'\n')))
bad('recipe bytes changed before projection',lambda:invoke(lambda rd,*_:setattr(rd,'recipe',rd.recipe+b'\n')))
bad('recovery recipe/current descriptor mismatch',lambda:invoke(lambda rd,mat,p,*_:p.__setitem__('recipe',{'path':'/fictional/wrong','sha256':'f'*64})))
def change_recipe(field,value):
 def mutate(rd,mat,p,h,r):
  if field in ('resource_contract','producer','baseline_partial_result'):r[field]=value
  else:r[field]=value
  rd.recipe=enc(r);rd.recipe_ref={'path':'/fictional/current-recipe.json','sha256':sha(rd.recipe)};p['recipe']=p['current_recipe']=rd.recipe_ref
 return mutate
for label,key,value in [('schema','schema','wrong'),('resource reserve','resource_contract',{'reserve_gib':0.0}),('producer','producer',{'sha256':'f'*64}),('original baseline','baseline_partial_result',{'sha256':'f'*64}),('reuse577','expected_reuse',576),('fresh117','expected_fresh',116),('typed resource int versus float','resource_contract',{'reserve_gib':7})]:bad('projection rejects '+label,lambda key=key,value=value:invoke(change_recipe(key,value)))
# Only the exact pinned function is selected: no migration adapter or module main.
cb=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='current_base');text=ast.get_source_segment(postraw.decode(),cb)
good('selector exact name and only function AST compilation',lambda:check("node.name=='v10_current_plan'"in text and 'body=selected' in text and 'len(selected)==1' in text and "namespace={'require':need,'same_json':same}"in text,'selector widened'))
# Independent use of the unchanged source-derived gate assignment with fictional inputs.
verify=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='verify')
def assigns(name):return [(i,n)for i,n in enumerate(verify.body)if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id==name for t in n.targets)]
projection_i,projection=assigns('base')[0];gate_i,gate=assigns('expected_gate')[0]
closure_i=next(i for i,n in enumerate(verify.body)if isinstance(n,ast.For)and 'gate plan in closed map'in ast.get_source_segment(postraw.decode(),n))
good('projection then closed-map verification then expected gate',lambda:check(projection_i<closure_i<gate_i and len(assigns('base'))==1,'wrong projection order'))
good('base is selected current_base result',lambda:check(isinstance(projection.value,ast.Call)and isinstance(projection.value.func,ast.Name)and projection.value.func.id=='current_base','raw historical base used'))
closure=verify.body[closure_i];closure_text=ast.get_source_segment(postraw.decode(),closure)
good('projection source/current recipe both in mandatory final map',lambda:check("plan['current_recipe']"in closure_text and "mat['ref']('source_migration')"in closure_text and "plan['base_plan']"in closure_text and "mat['ref']('plan')"in closure_text,'closed map incomplete'))
base,read,mat,plan,h,r,_=invoke();context={'mat':mat,'plan':plan,'base':base,'issuance':{'issued_utc':'fictional','fresh_root_absence':{'path':'/fictional/absence','sha256':'a'*64},'independent_boundary_review':{'path':'/fictional/review','sha256':'b'*64}},'pins':{'/fictional/input':'c'*64},'binding':{'auditor_bundle':{'history':'fictional'}},'original':{'history_ref':{'path':'/fictional/history','sha256':'d'*64}},'FALSE':{'proof_acceptance':False,'full_port_complete':False}}
exec(compile(ast.Module(body=[gate],type_ignores=[]),'<expected gate assignment only>','exec'),context);projected=context['expected_gate'];context['base']=h;exec(compile(ast.Module(body=[gate],type_ignores=[]),'<historical gate counterexample assignment only>','exec'),context);historical=context['expected_gate']
good('exact26 gate keeps historical base descriptor and current recipe fields',lambda:check(len(projected)==26 and projected['base_plan']==plan['base_plan']and projected['recipe_sha256']==plan['current_recipe']['sha256']and projected['command_argv']==r['command_argv'],'gate projection mismatch'))
good('raw historical gate differs in exactly four required projection fields',lambda:check({k for k in projected if projected[k]!=historical[k]}=={'recipe_sha256','expected_request_sha256','concrete_recipe','command_argv'},'historical gate counterexample mismatch'))
good('raw historical expected gate rejected by exact same predicate',lambda:check(not ns['same'](projected,historical),'old gate would compare equal'))
good('projected gate retains false proof/full flags',lambda:check(projected['proof_acceptance']is False and projected['full_port_complete']is False,'authority widened'))
result={'schema':'root_writer_current_projection_source_peer_checks_v1','passed':len(cases),'positive':sum(c['expected']=='pass'for c in cases),'refusal':sum(c['expected']=='refusal'for c in cases),'cases':cases,'checked_source_files':{str(postpath):POST_SHA,str(migrationpath):MIG_SHA},'source_function_selected_exactly':True,'projection_integrated_before_expected_gate':True,'actual_records_or_payloads_read':False,'full_verify_main_prepare_or_migration_io_executed':False,'proof_acceptance':False,'full_port_complete':False}
print(json.dumps(result,sort_keys=True))
