"""Independent inert MATV6 and guard-template source review; no full prepare."""
import ast,copy,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-boundary-builder-source-v6';O=Path(__file__).parent;checked={};checks=[]
def read(p,h=None):
 p=Path(p);b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or h==d,(str(p),d,h);checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(read(p,h))
def check(n,v):assert v,n;checks.append(n)
freeze=doc(H/'freeze.json','3fbc9fe782d657a4a8a1918972ae644f84072e686c210bf2d7e6c089421bc45d')
manifest=doc(H/'manifest.json','02e22af6f867d9fd80b028cabab6070fb27388bf3fb2a899bf43c9aff4054f4c')
for p,row in manifest['checked_files'].items():
 b=read(p,row['sha256']);assert len(b)==row['bytes']
check('all20 materializer source-author pins verified',len(manifest['checked_files'])==20)
old=read(E/'persistent-string-promotion-boundary-builder-source-v5/materialize_boundary.py','43efb916bc0ecc66a704a8bf9ad2314df7a9eb0a8577308126f287f6c0e87037').decode()
new=read(H/'materialize_boundary.draft.py','2c476048b5e84120214aa21608492c830ac6825fdab7fee5c2eafd1c473033ac').decode()
def defs(s):return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
a,b=defs(old),defs(new)
check('exact three materializer functions changed and no additions',set(a)==set(b)and{k for k in a if a[k]!=b[k]}=={'retained_pure_functions','source_closure','prepare'})
check('other28 materializer definitions byte-identical',sum(a[k]==b[k]for k in a)==28)
def assignments(s):return {n.targets[0].id:ast.dump(n,include_attributes=False)for n in ast.parse(s).body if isinstance(n,ast.Assign)and isinstance(n.targets[0],ast.Name)}
aa,bb=assignments(old),assignments(new)
check('only OUTPUT and SOURCES assignments changed',set(aa)==set(bb)and{k for k in aa if aa[k]!=bb[k]}=={'OUTPUT','SOURCES'})
check('pure fragment selection only V11 diagnostic labels changed',b['retained_pure_functions']==a['retained_pure_functions'].replace('exact V10 embedded migration source differs','exact V11 embedded migration source differs').replace('<pinned V10 historical/current source migration>','<pinned V11 historical/current source migration>'))
ns={'__name__':'inert_materializer_definitions_only'};exec(compile(new,'<inert MATV6 definitions>','exec'),ns)
check('exact two unresolved review descriptor hashes',[k for k,v in ns['SOURCES'].items()if v[1]is None]==['source_root','source_peer'])
check('output and future gate paths exact V6',ns['OUTPUT']==str(E/'persistent-string-promotion-boundary-bindings-v6')and ns['GATE_PATH']==ns['OUTPUT']+'/root-one-shot-gate.json')
class BombMemory:
 def __init__(self,*a,**k):raise RuntimeError('Memory must not be constructed')
original_memory=ns['Memory'];ns['Memory']=BombMemory
try:ns['prepare']({}, {})
except ValueError as e:check('inert prepare rejects before Memory constructor',str(e)=='complete SHA256')
else:raise AssertionError('inert prepare did not reject')
finally:ns['Memory']=original_memory
check('prepare current verifier has unwrapped snapshot and both provenance arguments',"legacy['v11_verify_current_recipe'](snapshot, plan, base, loop_provenance, pool_provenance)"in ast.unparse(ast.parse(b['prepare'])))
check('base source closure composes only historical Pool inside historical Loop',"guard['V10HistoricalSourceView'](guard['V11PoolHistoricalSourceView'](memory, 'bound', pool_provenance), 'bound', loop_provenance)"in ast.unparse(ast.parse(b['source_closure'])))
buffers={}
for key in ('legacy','guard','outer','observed_input_closure','source_migration','post'):
 p,h=ns['SOURCES'][key];buffers[p]=read(p,h)
class SourceMemory:
 def __init__(self,values):self.values=values
 def raw(self,ref):return self.values[ref['path']]
post={'__name__':'pure_post_functions'};exec(compile(buffers[ns['SOURCES']['post'][0]],'<pure post definitions>','exec'),post)
legacy,guard=ns['retained_pure_functions'](SourceMemory(buffers),post)
check('both retained selectors expose new public and old interfaces',all(name in scope for scope in (legacy,guard)for name in ('v10_provenance','v11_pool_provenance','v11_verify_current_recipe','V10HistoricalSourceView','V11PoolHistoricalSourceView')))
migration=defs(buffers[ns['SOURCES']['source_migration'][0]].decode())
check('complete migration selected in both interface namespaces',all(name in legacy and name in guard for name in migration))
bad=dict(buffers);p=ns['SOURCES']['guard'][0];text=bad[p].decode();old_literal="V11_STATUS = 'SOURCE_CANDIDATE'";assert old_literal in text;bad[p]=text.replace(old_literal,"V11_STATUS = 'UNREVIEWED'",1).encode()
try:ns['retained_pure_functions'](SourceMemory(bad),post)
except ValueError as e:check('guard embedded migration mismatch rejects',str(e)=='exact V11 embedded migration source differs')
else:raise AssertionError('changed guard migration accepted')
bad=dict(buffers);p=ns['SOURCES']['outer'][0];text=bad[p].decode();assert old_literal in text;bad[p]=text.replace(old_literal,"V11_STATUS = 'UNREVIEWED'",1).encode()
try:ns['retained_pure_functions'](SourceMemory(bad),post)
except ValueError as e:check('outer embedded migration mismatch rejects',str(e)=='exact V11 embedded migration source differs')
else:raise AssertionError('changed outer migration accepted')
finalizer=read(H/'finalize-source.py',manifest['checked_files'][str(H/'finalize-source.py')]['sha256']).decode()
check('future finalizer retains two-pin-only AST check',"{'source_root','source_peer'}"in finalizer and "ast.dump(old)==ast.dump(new)"in finalizer and "record['checked_files'].get(str(DRAFT))==DRAFT_SHA"in finalizer)
template=doc(E/'persistent-string-promotion-recovery-gate-source-v11/guard-command-template.json','9ba19598bf58b01a1821e2e7848db6d96f6cdd03a782589e48074c811920ed1b')
argv=template['argv'];check('exact guard template nine argv and one null',len(argv)==9 and [i for i,x in enumerate(argv)if x is None]==[8])
check('guard template selected interpreter isolated flags unchanged',argv[:4]==['/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12','-I','-B','-c'])
check('2394-byte loader hash unchanged',len(argv[4].encode())==2394 and hashlib.sha256(argv[4].encode()).hexdigest()=='3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694')
check('exact guard source argv descriptor',argv[5:7]==list(ns['SOURCES']['guard']))
check('exact V6 gate path and current outer metadata',argv[7]==ns['GATE_PATH']and template['outer']==dict(zip(('path','sha256'),ns['SOURCES']['outer'])))
check('template remains inert no authority',template['actual_gate']is template['actual_command_request']is None and all(template[k]is False for k in ('compiler_launch_authorized','execution_authorization','proof_acceptance','full_port_complete')))
read(Path(__file__))
result={'schema':'promotion_v11_independent_materializer_template_source_review_v1','reviewer':'gen5_actual_peer_resume','inert_draft_review_passed':True,'blocking_findings':[],'checks_passed':len(checks),'checks':checks,'checked_files':checked,'materializer_has_two_unresolved_review_pins':True,'finalized_materializer_source_review_passed':False,'scope':'Complete20-pin author source packet,28 unchanged definitions, three reviewed function deltas, exact pure fragment selectors and early inert rejection before Memory, and closed9argv guard template. No full prepare or real filesystem/process proof readers executed. Future materializer requires exacttwo-review-pin finalization and final source clearance.','execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=O/'materializer-template-review.json'
with p.open('x')as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'review':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'checks_passed':len(checks),'finalized_materializer_source_review_passed':False,'full_port_complete':False}))
