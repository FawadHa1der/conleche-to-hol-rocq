"""Bounded source/metadata diagnosis and extracted-helper regression tests.

No full module, provider, capture, archive, scan or proof job is executed.
The representation handoff is replaced by a recording stub with metadata oracles.
"""
import ast,copy,hashlib,json
from pathlib import Path
O=Path(__file__).parent
E=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence')
SOURCE=E/'persistent-string-promotion-recovery-gate-source-v13/recovery_operational_v13.py'
POLICY=E/'persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1/fixed-policy-v4.json'
PROVIDER=POLICY.parent/'provider.draft09.py'
checked={};checks=[];rejections=[]
def read(path,h=None):
 p=Path(path);assert p.is_relative_to(E.parent)
 b=p.read_bytes();digest=hashlib.sha256(b).hexdigest()
 assert len(b)<=16*2**20 and(h is None or h==digest)
 checked[str(p)]=digest;return b
def check(label,v):
 assert v,label
 checks.append(label)
def refuses(label,f,typ=ValueError,fragment=None):
 try:f()
 except Exception as e:
  assert isinstance(e,typ)and(fragment is None or fragment in str(e)),(label,type(e).__name__,str(e))
  checks.append(label);rejections.append({'case':label,'exception':type(e).__name__,'message':str(e)});return
 raise AssertionError('unexpected acceptance '+label)
def canon(v):return json.dumps(v,sort_keys=True,separators=(',',':'),allow_nan=False).encode()
raw=read(SOURCE);tree=ast.parse(raw)
def assigned(name):
 rows=[n for n in tree.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id==name]
 assert len(rows)==1
 return ast.literal_eval(rows[0].value)
anchors=assigned('V13_G7_ANCHORS')
check('G7 declares root_source and not source_root',len(anchors)==16 and 'root_source'in anchors and 'source_root'not in anchors)
function=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='v13_generation7_template_argv')
wrong=[n for n in ast.walk(function)if isinstance(n,ast.Subscript)and isinstance(n.value,ast.Name)and n.value.id=='V13_G7_ANCHORS'and isinstance(n.slice,ast.Constant)and n.slice.value=='source_root']
check('one exact erroneous lookup at original2196',len(wrong)==1 and wrong[0].lineno==2196)
old_literal=wrong[0].slice
lines=raw.splitlines(keepends=True);start=sum(map(len,lines[:old_literal.lineno-1]))+old_literal.col_offset;end=sum(map(len,lines[:old_literal.end_lineno-1]))+old_literal.end_col_offset
candidate=raw[:start]+b"'root_source'"+raw[end:]
fixedtree=ast.parse(candidate);fixedfunction=next(n for n in fixedtree.body if isinstance(n,ast.FunctionDef)and n.name==function.name)
oracle=copy.deepcopy(tree)
changed=0
for n in ast.walk(oracle):
 if isinstance(n,ast.Subscript)and isinstance(n.value,ast.Name)and n.value.id=='V13_G7_ANCHORS'and isinstance(n.slice,ast.Constant)and n.slice.value=='source_root':n.slice.value='root_source';changed+=1
check('entire module AST differs only in one dictionary key',changed==1 and ast.dump(oracle,include_attributes=False)==ast.dump(fixedtree,include_attributes=False))
check('all other source bytes unchanged',raw[:start]==candidate[:start]and raw[end:]==candidate[start+len(b"'root_source'"):])
check('archive source_root tag remains exact',candidate.count(b'archive87576.source_root_checked')==raw.count(b'archive87576.source_root_checked')==1)

# Inventory every direct lookup on top-level named *_ANCHORS dictionaries.
domains={}
for n in tree.body:
 if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id.endswith('_ANCHORS')and isinstance(n.value,ast.Dict):
  domains[n.targets[0].id]={ast.literal_eval(k)for k in n.value.keys}
parents={child:node for node in ast.walk(tree)for child in ast.iter_child_nodes(node)}
static=[];dynamic=[]
for n in ast.walk(tree):
 if not(isinstance(n,ast.Subscript)and isinstance(n.value,ast.Name)and n.value.id in domains):continue
 name=n.value.id
 if isinstance(n.slice,ast.Constant)and type(n.slice.value)is str:
  static.append({'line':n.lineno,'dictionary':name,'key':n.slice.value,'declared':n.slice.value in domains[name]})
 else:
  row={'line':n.lineno,'dictionary':name,'expression':ast.unparse(n.slice),'loop_domain':None}
  if isinstance(n.slice,ast.Name):
   parent=parents.get(n)
   while parent is not None:
    if isinstance(parent,ast.For)and isinstance(parent.target,ast.Name)and parent.target.id==n.slice.id:
     try:values=ast.literal_eval(parent.iter)
     except(ValueError,TypeError):values=None
     if type(values)in(tuple,list)and all(type(x)is str for x in values):row['loop_domain']=list(values);row['loop_line']=parent.lineno;row['all_declared']=set(values)<=domains[name]
     break
    parent=parents.get(parent)
  dynamic.append(row)
bad=[r for r in static if not r['declared']]
check('one invalid literal key across adjacent named anchor maps',bad==[{'line':2196,'dictionary':'V13_G7_ANCHORS','key':'source_root','declared':False}])
check('all dynamic named-anchor accesses have finite valid loop domains',bool(dynamic)and all(r.get('all_declared')is True for r in dynamic))

policy=json.loads(read(POLICY,'de41922a25350051238bf6a196da734f0f357e28d9cc8497442f0bb1d24b4d43'))
provider=read(PROVIDER,'b55630fa703309092b4cbbbf21e90287d89aca7ac570bfb652ac7fe0e5095ce3')
check('provider canonical map oracle unchanged',b"json.dumps(value,sort_keys=True,separators=(',',':'),allow_nan=False).encode()"in provider)
check('provider binds tag/source/full map before archive verification',b"source_ref==spec['source_record']"in provider and b"record[spec['source_field']]==mapping"in provider and b"_sha(_canon(mapping))==spec['logical_map_canonical_sha256']"in provider)
metadata={key:read(anchors[key]['path'],anchors[key]['sha256'])for key in ['template','loader','root_source','source_peer']}
docs={key:json.loads(value)for key,value in metadata.items()if key!='loader'}
tags=['archive87576.source_root_checked','archive87576.source_peer_checked']
for key,tag,count in [('root_source',tags[0],3214),('source_peer',tags[1],214)]:
 spec=policy['G7']['map_contexts'][tag];mapping=docs[key]['checked_files']
 check('policy tag binds exact descriptor '+tag,spec['source_record']==anchors[key]and spec['source_field']=='checked_files')
 check('full historical map count/hash '+tag,len(mapping)==spec['logical_map_entry_count']==count and hashlib.sha256(canon(mapping)).hexdigest()==spec['logical_map_canonical_sha256'])

# Compile only four pure predicates and the helper under test, never full module.
helpers=['need','exact','same','flags']
selected=[copy.deepcopy(n)for n in tree.body if isinstance(n,ast.FunctionDef)and n.name in helpers]
check('exact four dependency helper definitions',len(selected)==4 and {n.name for n in selected}==set(helpers))
legacy=object();history=object();provider_token=object();calls=[]
class Inputs:
 def __init__(self,values=None):self.docs=copy.deepcopy(docs if values is None else values);self.reads=[]
 def doc(self,ref):
  key=next(k for k in ['template','root_source','source_peer']if ref==anchors[k]);self.reads.append(('doc',key));return self.docs[key]
 def raw(self,ref):
  assert ref==anchors['loader'];self.reads.append(('raw','loader'));return metadata['loader']
def recorder(inputs,pins,passed_legacy,passed_history,passed_provider,tag,source_ref):
 assert passed_legacy is legacy and passed_history is history and passed_provider is provider_token
 spec=policy['G7']['map_contexts'][tag]
 assert source_ref==spec['source_record'],'stub exact source-record oracle'
 assert len(pins)==spec['logical_map_entry_count']and hashlib.sha256(canon(pins)).hexdigest()==spec['logical_map_canonical_sha256'],'stub complete-map oracle'
 calls.append({'tag':tag,'source_ref':copy.deepcopy(source_ref),'map_count':len(pins),'map_sha256':hashlib.sha256(canon(pins)).hexdigest()})
def compile_helper(node):
 module=ast.fix_missing_locations(ast.Module(body=copy.deepcopy(selected)+[copy.deepcopy(node)],type_ignores=[]))
 scope={k:assigned(k)for k in ['ROOT','PYTHON','V13_G7_COLLECTION_SCHEMA','V13_G7_OUTCOME_SCHEMA']}
 scope.update(V13_G7_ANCHORS=copy.deepcopy(anchors),v13_representation_checked_map=recorder)
 exec(compile(module,'<five-extracted-pure-functions-only>','exec'),scope)
 return scope[function.name]
old=compile_helper(function);new=compile_helper(fixedfunction)
def run(fun,values=None):
 calls.clear();inputs=Inputs(values);before=copy.deepcopy(inputs.docs)
 result=fun(inputs,legacy,history,representation_provider=provider_token)
 assert inputs.docs==before,'helper does not mutate its metadata'
 return result,inputs
refuses('original helper reproduces exact source_root KeyError',lambda:run(old),KeyError,'source_root')
check('original fails before any representation handoff',calls==[])
argv,inputs=run(new)
expected=list(docs['template']['argv']);expected[-1]=anchors['root_source']['sha256']
check('corrected helper returns exact nine-token argv',argv==expected and len(argv)==9)
check('template remains deferred and unchanged',docs['template']['argv'][-1]is None)
check('corrected helper performs only four exact metadata reads',inputs.reads==[('doc','template'),('raw','loader'),('doc','root_source'),('doc','source_peer')])
check('corrected helper forwards complete ordered root/peer maps',calls==[{'tag':tag,'source_ref':anchors[key],'map_count':count,'map_sha256':policy['G7']['map_contexts'][tag]['logical_map_canonical_sha256']}for key,tag,count in [('root_source',tags[0],3214),('source_peer',tags[1],214)]])
successful_handoffs=copy.deepcopy(calls)
for key,field,value in [('template','schema','wrong'),('template','cwd','/tmp'),('template','actual_dispatch_performed_by_template',True),('template','proof_acceptance',True),('template','stdout_encoding','compact'),('root_source','issuer','peer'),('root_source','source_review_passed',False),('root_source','actual_preservation_authorized_after_fresh_serial_admission',False),('root_source','compiler_launch_authorized',True),('source_peer','source_review_passed',False),('source_peer','blocking_findings',['failure']),('source_peer','execution_authorization',True)]:
 mutated=copy.deepcopy(docs);mutated[key][field]=value
 refuses('retained metadata rejection '+key+'.'+field,lambda mutated=mutated:run(new,mutated))
for key,field in [('root_source','independent_review'),('root_source','launcher'),('root_source','worker'),('source_peer','root_launcher'),('source_peer','worker'),('source_peer','recipe')]:
 mutated=copy.deepcopy(docs);mutated[key][field]['sha256']='0'*64
 refuses('retained descriptor rejection '+key+'.'+field,lambda mutated=mutated:run(new,mutated))
for key in ['root_source','source_peer']:
 for field in ['launcher','template','recipe','worker']:
  mutated=copy.deepcopy(docs);del mutated[key]['checked_files'][anchors[field]['path']]
  refuses('required map anchor rejection '+key+'.'+field,lambda mutated=mutated:run(new,mutated),ValueError,'source map omitted '+field)
 mutated=copy.deepcopy(docs);mutated[key]['checked_files']['/fictional/unexpected']='0'*64
 refuses('full map handed to stub oracle '+key,lambda mutated=mutated:run(new,mutated),AssertionError,'stub complete-map oracle')
for index,value in [(0,'/tmp/python'),(5,'/tmp/launcher'),(6,'0'*64),(7,'/tmp/root'),(8,'0'*64)]:
 mutated=copy.deepcopy(docs);mutated['template']['argv'][index]=value
 refuses('retained argv rejection token'+str(index),lambda mutated=mutated:run(new,mutated))
result={'schema':'promotion_v13_g7_anchor_key_independent_source_review_v1','source_diagnosis_passed':True,'blocking_findings_after_one_key_repair':[],'source':{'path':str(SOURCE),'sha256':checked[str(SOURCE)]},'predicted_single_key_candidate_sha256':hashlib.sha256(candidate).hexdigest(),'changed_source_literal':{'line':2196,'old':'source_root','new':'root_source'},'preserved_operation_tags':tags,'checks':checks,'check_count':len(checks),'rejections':rejections,'rejection_count':len(rejections),'checked_files':dict(sorted(checked.items())),'anchor_domains':{k:sorted(v)for k,v in domains.items()},'static_anchor_accesses':sorted(static,key=lambda r:r['line']),'dynamic_anchor_accesses':sorted(dynamic,key=lambda r:r['line']),'successful_stub_handoffs':successful_handoffs,'source_scope':'Only named anchor dictionary accesses in the canonical module were statically surveyed. Only the five extracted pure functions were executed against bounded historical metadata and a recording stub. This is not a whole-runtime or proof audit.','full_canonical_module_executed':False,'real_representation_provider_executed':False,'archive_or_payload_read_or_statted':False,'actual_target_writes':False,'runtime_admission':False,'proof_credit':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
b=(json.dumps(result,sort_keys=True,indent=2)+'\n').encode()
with(O/'review.json').open('xb')as f:f.write(b)
print(json.dumps({'review_sha256':hashlib.sha256(b).hexdigest(),'checks':len(checks),'rejections':len(rejections),'canonical_sha256':checked[str(SOURCE)],'predicted_candidate_sha256':hashlib.sha256(candidate).hexdigest(),'static_accesses':len(static),'dynamic_accesses':len(dynamic),'full_module_executed':False,'full_port_complete':False},sort_keys=True))
