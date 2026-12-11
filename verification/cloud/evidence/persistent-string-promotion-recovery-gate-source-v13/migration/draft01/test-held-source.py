"""Pure held-migration fixtures. All source/archive payload readers are fictional."""
import ast,copy,hashlib,json,re
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';D=Path(__file__).parent
checks=[];metadata={};checked={}
def ck(v,m):
 assert v,m
 checks.append(m)
def require(v,m):
 if not v:raise ValueError(m)
def same(a,b):return json.dumps(a,sort_keys=True,allow_nan=False)==json.dumps(b,sort_keys=True,allow_nan=False)
def refuse(f,m):
 try:f()
 except (ValueError,KeyError,TypeError):checks.append(m)
 else:raise AssertionError(m)
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and p.stat().st_size<=16*2**20;b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or d==h;checked[str(p)]=d;return b
def document(value):
 b=read(value['path'],value['sha256']);j=json.loads(b);metadata[(value['path'],value['sha256'])]=j;return j
source=read(D/'source_migration_v13.draft.py','9bc2acffdbb6034440e5acd03ed86ece1bf2e42e50d8018997f930ce2931356c').decode();tree=ast.parse(source)
selected={'v10_ref','v10_doc','V10HistoricalSourceView','V11PoolHistoricalSourceView','V12PoolHistoricalSourceView','V13PreparationHistoricalSourceView','v13_current_plan','_v13_verify_current_recipe','v13_require_activation','v13_preparation_provenance','v13_verify_current_recipe','v13_static_provenance'}
nodes=[]
for n in tree.body:
 if isinstance(n,ast.Assign):
  for x in ast.walk(n.value):
   if isinstance(x,ast.Call):assert isinstance(x.func,ast.Name)and x.func.id in ('Path','str')
  nodes.append(n)
 elif isinstance(n,(ast.FunctionDef,ast.ClassDef))and n.name in selected:nodes.append(n)
ns={'ROOT':R,'CLOUD':C,'E':str(E),'Path':Path,'re':re,'json':json,'hashlib':hashlib,'require':require,'same_json':same}
exec(compile(ast.Module(body=nodes,type_ignores=[]),'<selected held migration predicates>','exec'),ns)
class Snapshot:
 def __init__(self):self.reads=[]
 def file(self,path,digest=None):self.reads.append(('file',str(path),digest));return digest
 def json(self,path,digest=None):self.reads.append(('json',str(path),digest));return copy.deepcopy(metadata[(str(path),digest)])
class BoundOnly:
 def __init__(self):self.reads=[]
 def bind(self,path,digest,retain=True,gate=False):self.reads.append(('bind',str(path),digest,retain,gate));return b'fictional payload'
 def json(self,path,digest=None):self.reads.append(('json',str(path),digest));return copy.deepcopy(metadata[(str(path),digest)])
def provenance(prefix,schema):
 before=ns[prefix+'_BEFORE']if prefix!='V10'else ns['V10_BEFORE_SOURCE'];old=ns[prefix+'_OLD']if prefix!='V10'else ns['V10_OLD_SHA'];manifest=ns[prefix+'_MANIFEST']
 return {'schema':schema,'manifest':{'path':manifest,'sha256':'1'*64},'archive':{'path':str(Path(manifest).parent/'whole-failed-generation.tar.gz'),'sha256':'2'*64},'before_source':{'path':before,'sha256':old}}
prep=provenance('V13_PREP','persistent_string_promotion_v13_preparation_historical_source_provenance_v1')
for mode,cls in [('snapshot',Snapshot),('bound',BoundOnly)]:
 reader=cls();view=ns['V13PreparationHistoricalSourceView'](reader,mode,prep)
 ck(view.selected(ns['V13_PREP_SOURCE'],ns['V13_PREP_OLD'])==ns['V13_PREP_BEFORE'],'Preparation-only exact old source selection '+mode)
 view.file(ns['V13_PREP_SOURCE'],ns['V13_PREP_OLD']);ck(reader.reads[-1][1:3]==(ns['V13_PREP_BEFORE'],ns['V13_PREP_OLD']),'actual selected interface sends retained-before '+mode)
 other=str(R/'rocq/AguaLArenaPoolCopy0.v');ck(view.selected(other,ns['V12_POOL_NEW'])==other,'current Pool path not redirected '+mode)
 refuse(lambda:view.file(ns['V13_PREP_SOURCE'],ns['V13_PREP_NEW']),'current Preparation digest forbidden in historical view '+mode)
 refuse(lambda:view.file(ns['V13_PREP_BEFORE'],'f'*64),'wrong retained-before digest refused '+mode)
 view.map({ns['V13_PREP_SOURCE']:ns['V13_PREP_OLD']});ck(reader.reads[-1][1]==ns['V13_PREP_BEFORE'],'historical map uses same interface '+mode)
 if mode=='bound':
  view.bind(ns['V13_PREP_SOURCE'],ns['V13_PREP_OLD'],retain=False);ck(reader.reads[-1][-2:]==(False,False),'BoundOnly retain=False and gate=False preserved')
  refuse(lambda:view.bind(ns['V13_PREP_SOURCE'],ns['V13_PREP_OLD'],gate=True),'historical gate binding refused')
 else:refuse(lambda:view.bind(ns['V13_PREP_SOURCE'],ns['V13_PREP_OLD']),'snapshot bind refusal has no fallback')
refuse(lambda:ns['V13PreparationHistoricalSourceView'](Snapshot(),'guess',prep),'unknown reader mode rejected')
bad=copy.deepcopy(prep);bad['before_source']['sha256']='f'*64;refuse(lambda:ns['V13PreparationHistoricalSourceView'](Snapshot(),'snapshot',bad),'wrong provenance refused')
reader=Snapshot()
for call in [lambda:ns['v13_require_activation'](),lambda:ns['v13_static_provenance'](reader),lambda:ns['v13_preparation_provenance'](reader,{}),lambda:ns['v13_verify_current_recipe'](reader,{},{},{},{},{},prep)]:refuse(call,'public held route rejects before actual provenance')
ck(reader.reads==[],'held rejection performs no payload/metadata reader call')
# The private core is tested separately from activation. Frozen predecessor
# authority is represented by a narrow stub, not rerun or represented as live.
oldrecovery=document(ns['V13_FROZEN_V12']);newrecipe=document(ns['V13_V8_RECIPE']);oldrecipe=document(oldrecovery['current_recipe'])
for recipe in [newrecipe,oldrecipe]:
 for key in ('plan','pins','source_delta','pending_source_substitution','expected_request','concrete_recipe','reuse_derivation'):document(recipe[key])
oldrecipe['python']=metadata[(oldrecipe['concrete_recipe']['path'],oldrecipe['concrete_recipe']['sha256'])]['python_historical_identity']
prior={'resource_contract':oldrecipe['resource_contract'],'driver_sha256':oldrecipe['producer']['sha256'],'partial_certificate_sha256':oldrecipe['baseline_partial_result']['sha256'],'expected_reuse':577,'expected_fresh':117}
def prior_validator(snapshot,recovery,historical,loop,pool,newpool):
 ck(type(snapshot)is ns['V13PreparationHistoricalSourceView']and snapshot.mode=='snapshot','private core calls unchanged predecessor through exact Preparation view')
 ck(recovery==oldrecovery,'exact frozen V12 recovery selected')
 snapshot.file(ns['V13_PREP_SOURCE'],ns['V13_PREP_OLD'])
 return copy.deepcopy(prior),copy.deepcopy(oldrecipe)
ns['v12_verify_current_recipe']=prior_validator
recovery={'schema':'persistent_string_promotion_recovery_source_plan_v13','recipe':ns['V13_V8_RECIPE'],'current_recipe':ns['V13_V8_RECIPE'],'command_argv':newrecipe['command_argv'],'resource_contract':newrecipe['resource_contract']}
reader=Snapshot();answer,recipe=ns['_v13_verify_current_recipe'](reader,recovery,{},None,None,None,prep)
ck(answer['recipe']==ns['V13_V8_RECIPE']and answer['expected_request_sha256']==newrecipe['expected_request']['sha256'],'new current plan projects exact V8 recipe/request')
plan=metadata[(newrecipe['plan']['path'],newrecipe['plan']['sha256'])];files=[(p,d)for kind,p,d in reader.reads if kind=='file']
for row in plan['modules'].values():ck((str(R/row['path']),row['sha256'])in files,'all current694 source labels reach original unwrapped reader '+row['path'])
ck((ns['V13_PREP_BEFORE'],ns['V13_PREP_OLD'])in files and(ns['V13_PREP_SOURCE'],ns['V13_PREP_NEW'])in files,'historical old and physical new labels remain distinct')
for field,value in [('schema','persistent_string_promotion_recovery_source_plan_v12'),('resource_contract',{}),('command_argv',[])]:
 bad=copy.deepcopy(recovery);bad[field]=value;refuse(lambda:ns['_v13_verify_current_recipe'](Snapshot(),bad,{},None,None,None,prep),'wrong current recovery field rejected '+field)
key=(newrecipe['plan']['path'],newrecipe['plan']['sha256']);saved=copy.deepcopy(metadata[key]);metadata[key]['modules']['AguaLArenaPoolCopy0']['sha256']='0'*64
refuse(lambda:ns['_v13_verify_current_recipe'](Snapshot(),recovery,{},None,None,None,prep),'second module source delta rejected');metadata[key]=saved
key=(newrecipe['pending_source_substitution']['path'],newrecipe['pending_source_substitution']['sha256']);saved=copy.deepcopy(metadata[key]);metadata[key]['current_canonical_matches_candidate_pins']=True
refuse(lambda:ns['_v13_verify_current_recipe'](Snapshot(),recovery,{},None,None,None,prep),'historical pending record cannot silently claim source promotion');metadata[key]=saved
key=(newrecipe['reuse_derivation']['path'],newrecipe['reuse_derivation']['sha256']);saved=copy.deepcopy(metadata[key]);metadata[key]['failed_v7_artifacts_reusable']=True
refuse(lambda:ns['_v13_verify_current_recipe'](Snapshot(),recovery,{},None,None,None,prep),'failed generation origin credit rejected');metadata[key]=saved
report={'schema':'persistent_string_promotion_v13_held_migration_source_fixture_checks_v1','checks_passed':True,'check_count':len(checks),'checks':checks,'checked_source_metadata':checked,'source_sha256':'9bc2acffdbb6034440e5acd03ed86ece1bf2e42e50d8018997f930ce2931356c','public_held_rejection_before_reader':True,'prior_recipe_authority_stub_used_only_for_isolated_private_core_fixture':True,'snapshot_and_BoundOnly_fictional_payload_readers':True,'real_static_completed_provenance_executed':False,'scope':'Bounded source/metadata JSON only. All reader payloads are fictional; private core fixture stubs predecessor authority and does not claim historical full replay. Complete actual static promotion/preservation joins remain pending.','canonical_or_native_payloads_read':False,'operational_entrypoints_executed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
b=(json.dumps(report,sort_keys=True,indent=2)+'\n').encode()
with(D/'source-checks.json').open('xb')as f:f.write(b)
print(json.dumps({'checks':len(checks),'source_checks':{'path':str(D/'source-checks.json'),'sha256':hashlib.sha256(b).hexdigest()},'full_port_complete':False},sort_keys=True))
