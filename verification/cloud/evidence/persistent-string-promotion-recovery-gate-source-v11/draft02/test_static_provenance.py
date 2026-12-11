"""Finite metadata plus fictional readers. Never opens canonical/build/archive payloads."""
import ast,copy,datetime,hashlib,json,re
from pathlib import Path,PurePosixPath
H=Path(__file__).resolve().parent;C=H.parents[2];R=C.parents[1]
checks=[];pins={}
def check(name,v):
 if not v:raise AssertionError(name)
 checks.append(name)
def need(v,m):
 if not v:raise ValueError(m)
def same(a,b):
 return type(a)is type(b) and (a.keys()==b.keys()and all(same(a[k],b[k])for k in a)if type(a)is dict else len(a)==len(b)and all(same(x,y)for x,y in zip(a,b))if type(a)is list else a==b)
def read_source(p):
 assert p.is_relative_to(C);b=p.read_bytes();pins[str(p)]=hashlib.sha256(b).hexdigest();return b
def selected(p,ns):
 nodes=[n for n in ast.parse(read_source(p)).body if isinstance(n,(ast.Assign,ast.FunctionDef,ast.ClassDef))]
 exec(compile(ast.Module(body=nodes,type_ignores=[]),str(p),'exec'),ns)
ns={'ROOT':PurePosixPath(str(R)),'CLOUD':PurePosixPath(str(C)),'Path':PurePosixPath,'datetime':datetime,'hashlib':hashlib,'json':json,'re':re,'require':need,'same_json':same}
selected(H.parent/'draft01/source_migration_v11.draft.py',ns)
selected(H/'static_provenance.py',ns)
ns['V11_STATUS']='SOURCE_CANDIDATE'
ns['V11_GENERATION5_ROUTE']={'command_template':{'path':str(C/'evidence/persistent-string-promotion-generation5-preservation-root-source-v1/command-template.json'),'sha256':'543c9a437030a82c007e54e06e988daabde2d621a59e7d9ebd0507cf6a09e8c8'},'source_root_review':ns['V11_STATIC_PROVENANCE']['v5_source_root_review'],'source_peer_review':ns['V11_STATIC_PROVENANCE']['v5_source_peer_review']}
docs={};hashes={}
for name,value in ns['V11_STATIC_PROVENANCE'].items():
 need(value is not None,'root supplied static source descriptors')
 p=Path(value['path']);raw=read_source(p);need(hashlib.sha256(raw).hexdigest()==value['sha256'],'source metadata SHA')
 docs[str(p)]=json.loads(raw);hashes[str(p)]=value['sha256']
promotion=docs[ns['V11_STATIC_PROVENANCE']['canonical_promotion']['path']]
logical_files={promotion[k]['path']:promotion[k]['sha256']for k in ('canonical_source','retained_before_source','failed_build_source','root_source_review')}
class Memory:
 def __init__(self):self.docs=copy.deepcopy(docs);self.files=dict(logical_files);self.observed=[]
 def json(self,p,h):
  p=str(p);need(hashes[p]==h,'fictional descriptor matches retained metadata');self.observed.append(('json',p,h));return copy.deepcopy(self.docs[p])
 def file(self,p,h):
  p=str(p);need(self.files[p]==h,'fictional logical source digest');self.observed.append(('file',p,h));return h
class BoundOnly:
 def __init__(self):self.inner=Memory()
 def json(self,p,h):return self.inner.json(p,h)
 def bind(self,p,h,retain=True,gate=False):
  need(retain is False and gate is False,'ordinary bound-only source check');return self.inner.file(p,h)
for label,reader in [('snapshot',Memory()),('bound-only',BoundOnly())]:
 ns['v11_static_provenance'](reader);seen=reader.observed if label=='snapshot'else reader.inner.observed
 check(label+' unwrapped current canonical new source',('file',ns['V11_POOL_SOURCE'],ns['V11_POOL_NEW'])in seen)
 check(label+' retained historical source separate',('file',ns['V11_POOL_BEFORE'],ns['V11_POOL_OLD'])in seen)
 check(label+' no old canonical digest alias',('file',ns['V11_POOL_SOURCE'],ns['V11_POOL_OLD'])not in seen)
check('all8 static bindings complete',len(ns['V11_STATIC_PROVENANCE'])==8 and all(v is not None for v in ns['V11_STATIC_PROVENANCE'].values()))
check('no fresh runtime boundary/gate/absence in static keys',not any(any(s in k for s in ('fresh','boundary','history','gate'))for k in ns['V11_STATIC_PROVENANCE']))
def reject(name,call):
 try:call()
 except (ValueError,KeyError,TypeError):checks.append(name)
 else:raise AssertionError('accepted '+name)
class Bomb:
 def __getattr__(self,name):raise RuntimeError('unexpected backend '+name)
for key in ns['V11_STATIC_PROVENANCE']:
 old=ns['V11_STATIC_PROVENANCE'][key];ns['V11_STATIC_PROVENANCE'][key]=None
 reject('missing static binding fails before reader '+key,lambda:ns['v11_static_provenance'](Bomb()))
 ns['V11_STATIC_PROVENANCE'][key]=old
def mutate(group,key,value):
 m=Memory();m.docs[ns['V11_STATIC_PROVENANCE'][group]['path']][key]=value;return lambda:ns['v11_static_provenance'](m)
for key in ('source_repair_applied','all_694_v6_current_source_pins_match','archive_preservation_commit_pushed'):
 reject('promotion requires '+key,mutate('canonical_promotion',key,False))
for key in ('compiler_executed_for_repaired_source','failed_generation_modified','kernel_audit_performed','proof_acceptance','full_port_complete'):
 reject('promotion forbids '+key,mutate('canonical_promotion',key,True))
for key,value in [('old_source_sha256','0'*64),('archive_preservation_commit','short'),('issuer','peer'),('schema','old'),('root_failure_preservation',ns['V11_STATIC_PROVENANCE']['v5_whole_generation_manifest'])]:
 reject('promotion rejects changed '+key,mutate('canonical_promotion',key,value))
for group,key,value in [('v5_root_preservation_disposition','preserved_by_sessions',[46479]),('v5_root_preservation_disposition','failed_session',35992),('v5_root_preservation_disposition','usable_as_origin',True),('v5_independent_preservation_review','reviewer','root'),('v5_independent_preservation_review','blocking_findings',['x']),('v5_independent_preservation_review','preservation_collections',[]),('v5_whole_generation_manifest','outer_session',35992),('v5_whole_generation_manifest','kernel_executed',True),('v5_root_actual_review','per_poll_local_recorded_utc_available',True),('v5_root_actual_review','per_poll_clock_chronology_claimed',True),('v5_root_actual_review','archive_independently_decoded_by_root',True),('v5_source_root_review','source_review_passed',False),('v5_source_peer_review','source_review_passed',False)]:
 reject(group+' rejects changed '+key,mutate(group,key,value))
for key in ('canonical_source','retained_before_source','failed_build_source','root_source_review'):
 wrong=copy.deepcopy(promotion[key]);wrong['sha256']='0'*64;reject('changed promotion source descriptor '+key,mutate('canonical_promotion',key,wrong))
report={'schema':'promotion_v11_draft02_static_provenance_fictional_checks_v1','checks':checks,'passed':len(checks),'source_metadata_pins':pins,'scope':'Only finite source/retained metadata physically read. Canonical/source/build/archive paths below the fictional readers are logical descriptor labels and never opened. Valid flow models new source digests; it does not prove actual source bytes or admission.','production_guard_or_outer_executed':False,'actual_payload_read':False,'physical_boundary_prepared':False,'proof_acceptance':False,'full_port_complete':False}
p=H/'static-provenance-fixture-results.json'
with p.open('x')as f:json.dump(report,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'passed':len(checks),'result_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'full_port_complete':False}))
