"""Pure declaration-planner review; no payload stat/read or runtime binding."""
import ast,copy,hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');E=R/'verification/cloud/evidence';D=E/'persistent-string-promotion-boundary-selection-v10-draft';H=Path(__file__).parent
source=Path(sys.argv[1]);expected=sys.argv[2];output=sys.argv[3]
checked={};checks=[];findings=[]
def sha(b):return hashlib.sha256(b).hexdigest()
def check(label,value):
 if not value:raise AssertionError(label)
 checks.append(label)
def reject(label,fn):
 try:fn()
 except (ValueError,KeyError,TypeError):checks.append(label)
 else:raise AssertionError('accepted '+label)
def read(p,h=None):
 p=Path(p);check('bounded source/metadata '+str(p),p.is_relative_to(R/'verification/cloud') and p.stat().st_size<=32*2**20)
 raw=p.read_bytes();digest=sha(raw)
 if h is not None:check('exact metadata '+str(p),digest==h)
 if str(p)in checked:check('stable read '+str(p),checked[str(p)]==digest)
 checked[str(p)]=digest;return raw
def encode(v):return (json.dumps(v,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n').encode()
raw=read(source,expected);ns={'__name__':'_owned_planner_source_fixture'};exec(compile(raw,str(source),'exec'),ns)
tree=ast.parse(raw)
check('no entrypoint invocation',not any(isinstance(n,ast.If) or (isinstance(n,ast.Expr) and not (isinstance(n.value,ast.Constant) and type(n.value.value)is str)) for n in tree.body))
check('no filesystem/process/provider operation',not any(isinstance(n,ast.Call) and ((isinstance(n.func,ast.Name)and n.func.id in ('open','exec','eval','compile','__import__','create_owner'))or(isinstance(n.func,ast.Attribute)and n.func.attr in ('open','read_bytes','read_text','stat','lstat','write_bytes','write_text','mkdir','run','Popen')))for n in ast.walk(tree)))
template_raw=read(ns['TEMPLATE']['path'],ns['TEMPLATE']['sha256']);template=json.loads(template_raw)
metadata={ns['TEMPLATE']['path']:template_raw}
for d in template['known_source_anchors'].values():metadata[d['path']]=read(d['path'],d['sha256'])
reject('real pending configuration refuses',lambda:ns['derive_declared_selection'](template,metadata))
prefix=str(H/'FICTIONAL_NOT_CREATED');configuration=copy.deepcopy(template);records={}
def put(label,value):
 p=prefix+'/'+label; b=encode(value);metadata[p]=b;records[p]=value
 return {'path':p,'sha256':sha(b)}
slots=configuration['pending_pre_selection_descriptors']
slots['selection_assembler_source']={'path':str(source),'sha256':expected};metadata[str(source)]=raw
slots['role_specific_pre_selection_static_contract']=put('role-contract.json',{'schema':'owned_fictional_static_role_contract','execution_authorization':False,'full_port_complete':False})
for family,desc in [('downstream_component',template['known_source_anchors']['downstream_builder']),('selection_assembler_source',slots['selection_assembler_source'])]:
 peer={'schema':'owned_fictional_source_review','source_review_passed':True,'blocking_findings':[],'checked_files':{desc['path']:desc['sha256']},'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
 slots[family+'_peer']=put(family+'-peer.json',peer)
 root={**peer,'issuer':'root','independent_source_review':slots[family+'_peer']}
 slots[family+'_root']=put(family+'-root.json',root)
def derive(c=configuration,m=metadata):return ns['derive_declared_selection'](c,m)
result=derive();base=json.loads(metadata[template['known_source_anchors']['base_projection']['path']])['physical_input_refs'];policy=json.loads(metadata[template['known_source_anchors']['policy']['path']])
check('public resolved fixture retains all 15311 base pairs',len(base)==15311 and all(result['input_refs'].get(p)==h for p,h in base.items()))
check('all count accounting remains declarations',result['physical_bytes']is None and result['binding_recorded_utc']is None and result['generated_history']is None)
for k in ('exact_payload_contents_hashed','payload_stat_census_performed','all_later_controls_counted','complete_phase_budget_admitted','concrete_runtime_binding_emitted','execution_authorization','proof_acceptance','full_port_complete'):check('false '+k,result[k]is False)
check('generated history slot reserved',result['file_count']<16384 and result['file_count']==len(result['input_refs']))
check('every declared path has provenance',set(result['origins'])==set(result['input_refs']) and all(result['origins'].values()))
check('all exact metadata authorities selected',all(result['input_refs'].get(p)==h for p,h in result['authenticated_source_metadata'].items()))
check('no represented G7 or HOL physical input',not(set(result['input_refs'])&(set(policy['G7']['selected_logical_obligations'])|set(policy['whole_representations']))))
for slot in slots:
 c=copy.deepcopy(configuration);c['pending_pre_selection_descriptors'][slot]=None
 reject('missing static slot '+slot,lambda c=c:derive(c,metadata))
for label,change in [('known descriptor replay',lambda c:c['known_source_anchors']['materializer'].__setitem__('sha256','0'*64)),('changed limit',lambda c:c['limits'].__setitem__('fictional_extra_limit',1)),('unknown configuration field',lambda c:c.__setitem__('extra',False)),('history count changed',lambda c:c['history'].__setitem__('leaders',705))]:
 c=copy.deepcopy(configuration);change(c);reject(label,lambda c=c:derive(c,metadata))
missing=dict(metadata);missing.pop(template['known_source_anchors']['policy']['path']);reject('missing fixed policy bytes',lambda:derive(configuration,missing))
corrupt=dict(metadata);corrupt[template['known_source_anchors']['policy']['path']]+=b' ';reject('mismatched fixed policy bytes',lambda:derive(configuration,corrupt))
mutable=dict(metadata);mutable[template['known_source_anchors']['policy']['path']]=bytearray(mutable[template['known_source_anchors']['policy']['path']]);reject('mutable metadata bytes',lambda:derive(configuration,mutable))
def changed_review(slot,mutate):
 c=copy.deepcopy(configuration);m=dict(metadata);d=c['pending_pre_selection_descriptors'][slot];v=json.loads(m[d['path']]);mutate(v);b=encode(v);d['sha256']=sha(b);m[d['path']]=b
 if slot.endswith('_peer'):
  root=c['pending_pre_selection_descriptors'][slot[:-5]+'_root'];rv=json.loads(m[root['path']]);rv['independent_source_review']=dict(d);rb=encode(rv);root['sha256']=sha(rb);m[root['path']]=rb
 return c,m
logical=next(iter(policy['G7']['selected_logical_obligations']));whole=next(iter(policy['whole_representations']));basepath=next(iter(base))
proposal=json.loads(metadata[template['known_source_anchors']['root_paths_proposal']['path']])['paths'];future=proposal['capture']['BINDING']
for label,mutation in [('logical G7 required as physical',lambda v:v['checked_files'].__setitem__(logical,'0'*64)),('whole required as physical',lambda v:v['checked_files'].__setitem__(whole,'0'*64)),('future binding cycle',lambda v:v['checked_files'].__setitem__(future,'0'*64)),('conflicting old physical hash',lambda v:v['checked_files'].__setitem__(basepath,'0'*64)),('source omitted from checked map',lambda v:v['checked_files'].clear()),('positive runtime authorization',lambda v:v.__setitem__('execution_authorization',True)),('source failed',lambda v:v.__setitem__('source_review_passed',False)),('blocking finding',lambda v:v.__setitem__('blocking_findings',['owned failure']))]:
 c,m=changed_review('selection_assembler_source_peer',mutation);reject(label,lambda c=c,m=m:derive(c,m))
c,m=changed_review('selection_assembler_source_root',lambda v:v.__setitem__('independent_source_review',{'path':prefix+'/replayed','sha256':'0'*64}));reject('root peer join replay',lambda:derive(c,m))
c,m=changed_review('selection_assembler_source_root',lambda v:v.__setitem__('issuer','nonroot'));reject('root issuer mismatch',lambda:derive(c,m))
marker=prefix+'/do-not-recursively-follow'
c,m=changed_review('selection_assembler_source_peer',lambda v:v.__setitem__('historical_arbitrary_ledger',{'checked_files':{marker:'0'*64}}))
check('arbitrary historical ledger not recursively swallowed',marker not in derive(c,m)['input_refs'])
for rawjson in (b'{"x":1,"x":2}',b'{"x":NaN}',b'{"x":Infinity}',b'{"x":-Infinity}'):
 reject('strict JSON '+rawjson.decode(),lambda rawjson=rawjson:ns['_json'](rawjson))
try: ns['_json'](b'{"x":1e999}')
except ValueError:checks.append('overflow finite-float rejection')
else:findings.append('Overflow numeric token 1e999 becomes nonfinite float in _json.')
check('ordinary finite float preserved',ns['_json'](b'{"elapsed":0.25}')=={'elapsed':0.25})
# Selected additive correction and exact source/metadata freeze.
author=D/'assembler-source-v1'
mf=json.loads(read(author/'manifest-v3.json','2fc8ee9c6415880d58ddea67ea82ee15d59b4ba7714e4b15c24b9672424ae857'))
for path,digest in mf['files'].items():read(path,digest)
read(author/'freeze-v3.json','34981d663ae322830520e4109c1254c4df5bf1bb795b89fb19fba2d22530e413')
old=read(author/'planner.draft01.py','2fec1cfa23164595b68da05ef1fd1940345d15cdb5cbcf26d0ec9f367310a6a9')
def definitions(b):
 s=b.decode();return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)}
before,after=definitions(old),definitions(raw)
check('only three inherited definitions changed',{name for name in before if before[name]!=after[name]}=={'_json','_merge','derive_declared_selection'})
check('only two pure helpers added',set(after)-set(before)=={'_finite_float','_initial_forbidden'})
def stable_ast(b):
 t=ast.parse(b);t.body=[n for n in t.body if not(isinstance(n,ast.FunctionDef)and n.name in ('_json','_merge','derive_declared_selection','_finite_float','_initial_forbidden'))and not(isinstance(n,ast.Import)and [a.name for a in n.names]==['math'])];return ast.dump(t)
check('all other AST and constants conserved',stable_ast(old)==stable_ast(raw))
future_paths={value for role in proposal.values()for value in role.values()}
directories={proposal['capture']['ATTEMPT'],proposal['capture']['DEST'],proposal['boundary']['HERE'],proposal['boundary']['OUT'],proposal['writer']['ATTEMPT'],proposal['writer']['DEST']}
directories.update(str(Path(proposal[role]['SELF']).parent)for role in proposal)
for forbidden in sorted(future_paths|directories|{p+'/owned-child'for p in directories}):
 reject('exact future path or descendant '+forbidden,lambda forbidden=forbidden:ns['_merge']({}, {}, {forbidden:'a'*64},'owned',ns['_initial_forbidden'](set(policy['G7']['selected_logical_obligations'])|set(policy['whole_representations']),proposal)))
for role,key in [('capture','SELF'),('capture','RUNNER_REVIEW'),('capture','REQUEST'),('boundary','ROOT_REVIEW'),('writer','SELF'),('writer','BOUNDARY_ACCEPTANCE')]:
 blocked=proposal[role][key];c,m=changed_review('selection_assembler_source_peer',lambda v,blocked=blocked:v['checked_files'].__setitem__(blocked,'a'*64))
 reject('public future authority refusal '+role+'/'+key,lambda c=c,m=m:derive(c,m))
for directory in (proposal['capture']['ATTEMPT'],proposal['boundary']['HERE'],str(Path(proposal['capture']['SELF']).parent)):
 c,m=changed_review('selection_assembler_source_peer',lambda v,directory=directory:v['checked_files'].__setitem__(directory+'/owned-future-source.json','a'*64))
 reject('public future directory descendant refusal '+directory,lambda c=c,m=m:derive(c,m))
check('generic held builder and collector root remain selected',all(result['input_refs'].get(template['known_source_anchors'][k]['path'])==template['known_source_anchors'][k]['sha256']for k in ('downstream_builder','collector_root')))
pins16383={prefix+'/cap/'+str(i):'a'*64 for i in range(16383)}
ns['_merge'](pins16383,{}, {prefix+'/cap/0':'a'*64},'owned',set());check('16383 including duplicate retains history slot',len(pins16383)==16383)
reject('16384 refuses before history',lambda:ns['_merge'](dict(pins16383),{}, {prefix+'/cap/new':'a'*64},'owned',set()))
check('corrected parser has no unresolved finding',not findings)

# Candidate source-independent representation of the fixture result is a digest
# and count only. Never serialize its map/configuration or fabricated reviews.
out={'schema':'promotion_v13_selection_planner_independent_checks_v1','source':{'path':str(source),'sha256':expected},'checks':checks,'check_count':len(checks),'checked_files':checked,'blocking_findings':findings,'public_positive_fixture':{'configuration_and_pending_reviews':'owned fictional, in memory only','fixed_metadata':'exact pinned retained source/metadata','declared_file_count':result['file_count'],'declaration_sha256':sha(encode(result)),'physical_bytes':None,'runtime_binding_written':False},'production_selection_derived':False,'payload_stat_census_performed':False,'payload_contents_read':False,'provider_called':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(H/output).open('x')as f:json.dump(out,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'check_count':len(checks),'blocking_findings':findings,'owned_fixture_count':result['file_count'],'checks_sha256':sha((H/output).read_bytes()),'no_runtime_binding':True}))
