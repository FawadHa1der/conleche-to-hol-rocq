"""In-memory source-routing/recipe checks; no canonical/native/archive payload reads."""
import ast,copy,datetime,hashlib,json,re
from pathlib import Path,PurePosixPath
H=Path(__file__).parent;C=H.parents[2];R=C.parents[1]
pins={};checks=[]
def check(name,value):
 if not value:raise AssertionError(name)
 checks.append(name)
def need(value,message):
 if not value:raise ValueError(message)
def same(a,b):
 return type(a)is type(b) and (a.keys()==b.keys() and all(same(a[k],b[k]) for k in a) if type(a)is dict else len(a)==len(b) and all(same(x,y) for x,y in zip(a,b)) if type(a)is list else a==b)
def reject(name,call):
 try:call()
 except (ValueError,KeyError,TypeError,AssertionError):checks.append(name)
 else:raise AssertionError('accepted '+name)
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C) and p.suffix in ('.py','.json')
 raw=p.read_bytes();sha=hashlib.sha256(raw).hexdigest();assert h is None or h==sha
 pins[str(p)]=sha;return raw
builder={'__file__':str(H/'build-source.py'),'__name__':'source_fixture_builder'}
exec(compile(read(H/'build-source.py'),str(H/'build-source.py'),'exec'),builder)
source,conservation=builder['build'](None)
pins.update(builder['checked'])
support={'ROOT':PurePosixPath(str(R)),'CLOUD':PurePosixPath(str(C)),'Path':PurePosixPath,
 'require':need,'same_json':same,'json':json,'re':re,'hashlib':hashlib,'datetime':datetime}
nodes=[n for n in ast.parse(source).body if isinstance(n,(ast.Assign,ast.FunctionDef,ast.ClassDef))]
ns=dict(support);exec(compile(ast.Module(body=nodes,type_ignores=[]),'<fictional V12 migration>','exec'),ns)
class Bomb:
 def __getattr__(self,n):raise RuntimeError('unexpected reader access while pending '+n)
reject('missing promotion refuses before reader',lambda:ns['v12_static_provenance'](Bomb()))
check('exact11 immutable null source anchors',len(ns['V12_INERT_V7_ANCHORS'])==11 and all(v is None for v in ns['V12_INERT_V7_ANCHORS'].values()))
check('seven historical static anchors real and promotion explicitly pending',len(ns['V12_STATIC_PROVENANCE'])==8 and ns['V12_STATIC_PROVENANCE']['canonical_promotion']is None and all(v is not None for k,v in ns['V12_STATIC_PROVENANCE'].items() if k!='canonical_promotion'))
docs={};hashes={}
def get(value):
 raw=read(value['path'],value['sha256']);docs[value['path']]=json.loads(raw);hashes[value['path']]=value['sha256'];return docs[value['path']]
old_recovery=get(ns['V12_FROZEN_V11']);older_recovery=get(ns['V11_FROZEN_V10'])
r5=get(older_recovery['current_recipe']);r6=get(old_recovery['current_recipe']);r7=get(ns['V12_V7_RECIPE'])
for recipe in (r5,r6,r7):
 for key in ('concrete_recipe','expected_request','source_delta','plan','pins','reuse_derivation'):get(recipe[key])
 for key in ('old_plan','old_pins'):get(docs[recipe['source_delta']['path']][key])
 if 'pending_source_substitution'in recipe:get(recipe['pending_source_substitution'])
frozen=copy.deepcopy(docs)
def provenance(generation,old,before,manifest):
 return {'schema':f'persistent_string_promotion_v{generation}_pool_historical_source_provenance_v1','manifest':{'path':manifest,'sha256':str(generation)[-1]*64},
  'archive':{'path':str(PurePosixPath(manifest).parent/'whole-failed-generation.tar.gz'),'sha256':str(generation)[-1]*64},'before_source':{'path':before,'sha256':old}}
pool31=provenance(11,ns['V11_POOL_OLD'],ns['V11_POOL_BEFORE'],ns['V11_POOL_MANIFEST'])
pool5167=provenance(12,ns['V12_POOL_OLD'],ns['V12_POOL_BEFORE'],ns['V12_POOL_MANIFEST'])
pool31['manifest']=dict(ns['V11_STATIC_PROVENANCE']['v5_whole_generation_manifest'])
pool5167['manifest']=dict(ns['V12_STATIC_PROVENANCE']['v6_whole_generation_manifest'])
loop={'schema':'persistent_string_promotion_v10_historical_source_provenance_v1',
 'manifest':{'path':ns['V10_MANIFEST'],'sha256':'3'*64},
 'archive':{'path':str(PurePosixPath(ns['V10_MANIFEST']).parent/'whole-failed-generation.tar.gz'),'sha256':'4'*64},
 'before_source':{'path':ns['V10_BEFORE_SOURCE'],'sha256':ns['V10_OLD_SHA']}}
files={str(R/row['path']):row['sha256'] for row in docs[r7['plan']['path']]['modules'].values()}
for p in (pool31,pool5167,loop):
 for k in ('archive','before_source'):files[p[k]['path']]=p[k]['sha256']
for recipe in (r6,r7):
 for key in ('producer','baseline_partial_result'):files[recipe[key]['path']]=recipe[key]['sha256']
 pending=docs[recipe['pending_source_substitution']['path']]
 for key in ('candidate_source','repair_freeze','retained_before_source'):files[pending[key]['path']]=pending[key]['sha256']
class Memory:
 def __init__(self):self.docs=copy.deepcopy(frozen);self.files=dict(files);self.seen=[]
 def json(self,p,h):
  p=str(p);need(hashes[p]==h,'fixture metadata hash label');self.seen.append(('json',p,h));return copy.deepcopy(self.docs[p])
 def file(self,p,h=None):
  p=str(p);need(self.files[p]==h,'fixture logical source digest '+p);self.seen.append(('file',p,h));return h
 def bind(self,p,h,retain=True,gate=False):return self.file(p,h)
base={'resource_contract':copy.deepcopy(r5['resource_contract']),'driver_sha256':r5['producer']['sha256'],
 'partial_certificate_sha256':r5['baseline_partial_result']['sha256'],'expected_reuse':577,'expected_fresh':117,
 'predecessor':{'fictional_sentinel':'preserved'}}
d5=docs[r5['source_delta']['path']]
old_request=copy.deepcopy(docs[r5['expected_request']['path']]);old_request.update(build='/workspace/.proof-native/linux-persistent-string-promotion-v4',plan=d5['old_plan']['path'],source_pins=d5['old_pins']['path'])
old_argv=list(r5['command_argv'])
for flag,key in (('--build','build'),('--plan','plan'),('--source-pins','source_pins')):old_argv[old_argv.index(flag)+1]=old_request[key]
def fictional_original_recipe(reader,historical):
 reader.file(ns['V10_OLD_SOURCE'],ns['V10_OLD_SHA']);reader.file(ns['V11_POOL_SOURCE'],ns['V11_POOL_OLD'])
 return {'outer_request_expected':copy.deepcopy(old_request),'command_argv':list(old_argv),
  'python':docs[r5['concrete_recipe']['path']]['python_historical_identity'],
  'plan_sha256':d5['old_plan']['sha256'],'source_pins_sha256':d5['old_pins']['sha256']}
def fictional_prior_static(reader):
 # Explicit authority mock only: exercise the exact historical canonical read.
 reader.file(ns['V11_POOL_SOURCE'],ns['V11_POOL_NEW']);return None
ns['verify_recipe']=fictional_original_recipe;ns['v11_static_provenance']=fictional_prior_static
recovery={'schema':'persistent_string_promotion_recovery_source_plan_v12','current_recipe':ns['V12_V7_RECIPE'],
 'recipe':ns['V12_V7_RECIPE'],'command_argv':r7['command_argv'],'resource_contract':r7['resource_contract']}
def core(memory=None,record=None):return ns['_v12_verify_current_recipe'](memory or Memory(),record or recovery,copy.deepcopy(base),loop,pool31,pool5167)
m=Memory();current,recipe=core(m)
check('conserved V11 then V10 recipe chain reaches V7',recipe['plan']==r7['plan'])
check('predecessor metadata preserved',current['predecessor']==base['predecessor'])
for label,path,h,retained in [('Loop5bad',ns['V10_OLD_SOURCE'],ns['V10_OLD_SHA'],ns['V10_BEFORE_SOURCE']),('Pool31b',ns['V11_POOL_SOURCE'],ns['V11_POOL_OLD'],ns['V11_POOL_BEFORE']),('Pool5167',ns['V12_POOL_SOURCE'],ns['V12_POOL_OLD'],ns['V12_POOL_BEFORE'])]:
 check(label+' uses exact retained physical path',('file',retained,h)in m.seen and ('file',path,h)not in m.seen)
check('current809b remains canonical unwrapped',('file',ns['V12_POOL_SOURCE'],ns['V12_POOL_NEW'])in m.seen)
check('currentLoop9b remains canonical unwrapped',('file',ns['V10_OLD_SOURCE'],ns['V10_NEW_SHA'])in m.seen)
check('all694 current canonical file requests',all(('file',str(R/row['path']),row['sha256'])in m.seen for row in docs[r7['plan']['path']]['modules'].values()))
check('fixture metadata never rewritten',m.docs==frozen)
view=ns['V12PoolHistoricalSourceView'](Memory(),'snapshot',pool5167)
for h in (None,'0'*64,ns['V11_POOL_OLD'],ns['V12_POOL_NEW']):reject('5167 view rejects other digest '+str(h),lambda h=h:view.file(ns['V12_POOL_SOURCE'],h))
reject('5167 view rejects wrong retained digest',lambda:view.file(ns['V12_POOL_BEFORE'],'0'*64))
class BoundOnly:
 def __init__(self):self.inner=Memory()
 def bind(self,p,h,retain=True,gate=False):need(gate is False,'ordinary historical bind');return self.inner.file(p,h)
 def json(self,p,h):return self.inner.json(p,h)
b=BoundOnly();v=ns['V12PoolHistoricalSourceView'](b,'bound',pool5167);v.file(ns['V12_POOL_SOURCE'],ns['V12_POOL_OLD'])
check('bound-only reader routes exact5167',('file',ns['V12_POOL_BEFORE'],ns['V12_POOL_OLD'])in b.inner.seen)
bad=Memory();bad.files[ns['V12_POOL_SOURCE']]=ns['V12_POOL_OLD'];reject('unpromoted5167 canonical rejected',lambda:core(bad))
for name,path,mutate in [
 ('wrong runtime schema',None,lambda d:d.update(schema='persistent_string_promotion_recovery_source_plan_v11')),
 ('extra source anchor',ns['V12_V7_RECIPE']['path'],lambda d:d['actual_anchors'].update(extra=None)),
 ('source anchor activated',ns['V12_V7_RECIPE']['path'],lambda d:d['actual_anchors'].update(canonical_promotion={})),
 ('failed V6 reusable',ns['V12_V7_RECIPE']['path'],lambda d:d.update(failed_v6_generation_reusable_or_accepted=True)),
 ('changed compiler cap',ns['V12_V7_RECIPE']['path'],lambda d:d['resource_contract']['fixed_arguments'].update(compile_seconds=301)),
 ('changed producer',ns['V12_V7_RECIPE']['path'],lambda d:d['producer'].update(sha256='0'*64)),
 ('changed original origin',ns['V12_V7_RECIPE']['path'],lambda d:d['baseline_partial_result'].update(sha256='0'*64)),
 ('changed partition',r7['reuse_derivation']['path'],lambda d:d['reuse_in_new_topological_order'].reverse()),
 ('failed V6 object reused',r7['reuse_derivation']['path'],lambda d:d.update(failed_v6_artifacts_reusable=True)),
 ('historical pending upgraded',r7['pending_source_substitution']['path'],lambda d:d.update(canonical_promoted=True)),
 ('changed pending before',r7['pending_source_substitution']['path'],lambda d:d['retained_before_source'].update(path=ns['V11_POOL_BEFORE'])),
 ('second module changed',r7['plan']['path'],lambda d:d['modules']['AguaLArenaPoolCopy0Memory'].update(sha256='0'*64)),
 ('changed old pins',r7['source_delta']['path'],lambda d:d['old_pins'].update(sha256='0'*64)),
]:
 if path is None:
  r=copy.deepcopy(recovery);mutate(r);reject(name,lambda r=r:core(record=r))
 else:
  m=Memory();mutate(m.docs[path]);reject(name,lambda m=m:core(m))
report={'schema':'promotion_v12_migration_core_source_checks_v1','checks':checks,'check_count':len(checks),
 'checked_source_metadata':pins,'conservation':conservation,
 'scope':'In-memory fictional logical payloads. Original V4 authority and V11 static authority are explicit mocks; all three recipe validators and historical-view routing execute unchanged through the new V12 core. Actual source/archive/origin bytes and runtime admission are not checked.',
 'actual_payload_read':False,'runtime_prepare_performed':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
out=H/'core-fixture-results-v2.json'
with out.open('xb')as f:f.write((json.dumps(report,indent=2,sort_keys=True,allow_nan=False)+'\n').encode())
print(json.dumps({'checks':len(checks),'report_sha256':hashlib.sha256(out.read_bytes()).hexdigest(),'full_port_complete':False},sort_keys=True))
