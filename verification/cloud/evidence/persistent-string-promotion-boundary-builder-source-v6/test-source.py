"""Source conservation and fictional pure-selector checks. No full preparation or payload I/O."""
import ast,copy,hashlib,json
from pathlib import Path
H=Path(__file__).parent;R=H.parents[3];checks=[];checked={}
def read(p,h=None):
 p=Path(p);b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or h==d,(str(p),d,h);checked[str(p)]=d;return b
def check(n,v):
 if not v:raise AssertionError(n)
 checks.append(n)
def reject(n,fn):
 try:fn()
 except ValueError:checks.append(n)
 else:raise AssertionError(n+' accepted')
candidate=H/'materialize_boundary.draft.py';new=read(candidate).decode();report=json.loads(read(H/'conservation.json'))
old=read(report['baseline']['path'],report['baseline']['sha256']).decode()
def defs(s):return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
od,nd=defs(old),defs(new)
check('exact three changed function definitions',sorted(k for k in od if od[k]!=nd[k])==['prepare','retained_pure_functions','source_closure'])
check('all31 names unchanged',set(od)==set(nd)and len(od)==31)
for k in sorted(set(od)-{'prepare','retained_pure_functions','source_closure'}):check('byte-identical '+k,od[k]==nd[k])
ns={'__name__':'_inert_source_fixture'};exec(compile(new,str(candidate),'exec'),ns)
check('exactly two unresolved source review pins',[k for k,v in ns['SOURCES'].items()if v[1]is None]==['source_root','source_peer'])
check('freshV6 output selected',ns['OUTPUT'].endswith('/persistent-string-promotion-boundary-bindings-v6'))
check('new root/peer review paths exact',all(ns['SOURCES'][k][0].endswith('-source-review-v11.json')for k in ('source_root','source_peer')))
class BackendTouched(RuntimeError):pass
class Bomb:
 def __getattr__(self,k):raise BackendTouched(k)
 def __iter__(self):raise BackendTouched('iter')
def memory_bomb(*args,**kwargs):raise BackendTouched('Memory constructor called')
ns['Memory']=memory_bomb
original_sources=dict(ns['SOURCES'])
for name,root,peer in [('both null',None,None),('root null',None,'a'*64),('peer null','b'*64,None),('root malformed','x'*64,'a'*64),('peer malformed','b'*64,'x'*64)]:
 ns['SOURCES']=dict(original_sources)
 for key,h in [('source_root',root),('source_peer',peer)]:ns['SOURCES'][key]=(ns['SOURCES'][key][0],h)
 reject('inert prepare rejects before backend: '+name,lambda:ns['prepare'](Bomb(),Bomb()))
ns['SOURCES']=original_sources
raws={}
for key in ('legacy','guard','outer','source_migration','observed_input_closure','post'):
 p,h=ns['SOURCES'][key];raws[p]=read(p,h)
post={'__name__':'_pure_post_fixture'};exec(compile(raws[ns['SOURCES']['post'][0]],ns['SOURCES']['post'][0],'exec'),post)
class SourceMemory:
 def __init__(self,changes=None):self.raws=dict(raws);self.raws.update(changes or {});self.observed=[]
 def raw(self,value):
  self.observed.append(value['path']);return self.raws[value['path']]
mem=SourceMemory();legacy,guard=ns['retained_pure_functions'](mem,post)
check('exact selector accepts shared frozen V11 source',all(k in legacy and k in guard for k in ('v10_provenance','v10_verify_current_recipe','v11_pool_provenance','v11_verify_current_recipe','V10HistoricalSourceView','V11PoolHistoricalSourceView')))
check('selector reads only finite source labels',set(mem.observed)<=set(raws))
migration_path=ns['SOURCES']['source_migration'][0];migration=raws[migration_path].decode()
oldmig=read(H.parent/'persistent-string-promotion-recovery-gate-source-v10/source_migration.py','54e6e9cfcd1ad403185e9bf238d5f5e919f1e5712b513945e311672dce9aecd5').decode()
check('standalone retains exact entire V10 prefix',migration.startswith(oldmig))
for key in ('guard','outer'):
 path=ns['SOURCES'][key][0];s=raws[path].decode();tree=ast.parse(s)
 n=next(n for n in tree.body if isinstance(n,ast.Assign)and isinstance(n.targets[0],ast.Name)and n.targets[0].id=='V11_POOL_OLD');segment=ast.get_source_segment(s,n)
 altered=s.replace(segment,"V11_POOL_OLD = '"+'0'*64+"'",1).encode()
 reject('selector rejects changed '+key+' migration constant',lambda path=path,altered=altered:ns['retained_pure_functions'](SourceMemory({path:altered}),post))
 duplicate=(s+'\n'+segment+'\n').encode()
 reject('selector rejects duplicate '+key+' migration node',lambda path=path,duplicate=duplicate:ns['retained_pure_functions'](SourceMemory({path:duplicate}),post))
 n=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='v11_static_provenance');segment=ast.get_source_segment(s,n);altered=s.replace(segment,'def v11_static_provenance(reader):\n    return {}',1).encode()
 reject('selector rejects changed '+key+' provenance function',lambda path=path,altered=altered:ns['retained_pure_functions'](SourceMemory({path:altered}),post))
prepare=ast.parse(nd['prepare']).body[0];text=ast.unparse(prepare)
check('Loop provenance uses unwrapped Memory',"legacy['v10_provenance'](memory, {'jobs': binding['post_disposition_jobs']})"in text)
check('Pool provenance uses unwrapped Memory',"legacy['v11_pool_provenance'](memory, {'jobs': binding['post_disposition_jobs']})"in text)
check('current V6 replay uses unwrapped lexical snapshot',"legacy['v11_verify_current_recipe'](snapshot, plan, base, loop_provenance, pool_provenance)"in text)
check('history retains binding timestamp',"'recorded_utc': binding['recorded_utc']"in text)
check('history retains exact Memory construction',text.count('history_ref = memory.add_history(history)')==1)
check('complete history/public generation route unchanged after core replay',nd['prepare'][nd['prepare'].index(" previous=legacy['predecessors']"):]==od['prepare'][od['prepare'].index(" previous=legacy['predecessors']"):])
closure=ast.unparse(ast.parse(nd['source_closure']).body[0])
check('only original V7 closure nested two historical views',"guard['V10HistoricalSourceView'](guard['V11PoolHistoricalSourceView'](memory, 'bound', pool_provenance), 'bound', loop_provenance)"in closure)
check('current root checked map physically bound',"memory.map(root['checked_files'])"in closure)
check('all finite caps preserved by unchanged Memory',od['Memory']==nd['Memory'])
read(Path(__file__))
result={'schema':'promotion_boundary_materializer_v6_source_tests_v1','checks':checks,'check_count':len(checks),'checked_source_files':checked,'scope':'Source byte/AST conservation, exact embedded source selection on supplied source buffers, and inert prepare early-rejection with a throwing Memory replacement. No real or fictional full preparation, Snapshot payload observation, process scan, archive access, gate issuance or proof execution.','full_prepare_executed':False,'inert_prepare_early_rejection_exercised':True,'actual_payloads_read':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
p=H/'source-test-results.json'
with p.open('x')as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'check_count':len(checks),'result_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'full_prepare_executed':False,'full_port_complete':False}))
