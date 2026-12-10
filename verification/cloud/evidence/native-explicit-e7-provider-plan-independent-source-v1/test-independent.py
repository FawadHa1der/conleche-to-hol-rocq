"""Independent adversarial pure fixtures, including selected meta-loop AST; no providers."""
from pathlib import Path
import ast,builtins,collections,contextlib,copy,hashlib,io,json,os,re,socket,stat,subprocess,sys
from unittest.mock import patch
ROOT=Path('/workspace/conleche-to-hol-rocq');C=ROOT/'verification/cloud';E=C/'evidence'
AUTHOR=E/'native-explicit-e7-provider-plan-source-v1';HERE=E/'native-explicit-e7-provider-plan-independent-source-v1'
PINS={AUTHOR/'provider_plan.py':'aa18cdf70b7beeccf10c6467346017c7d4a3362f2ca2eaecfbf234bd8cdecabe',
      AUTHOR/'fixture_factory.py':'bab2dc49cb7d773c386b253625acabfb0168e909a373253eb9fd7b11ac60c3c8',
      AUTHOR/'schema.json':'12a9a5edfccf76b87824694e8d089fd37f5dc4ae244bfa1e001cb1a939ede9fd',
      AUTHOR/'test_provider_plan.py':'ca51d5e551eef6b4788a639a59122896f3c94ae8b1a445bfe2a2b686b8183a50',
      E/'native-explicit-e7-source-design-v18/source-frontier.json':'2b31ef124e68e70ea64cac14eee3a1901af5e82f79ee82504141bf3c37ebf1e5'}
buffers={p:p.read_bytes()for p in PINS};assert all(hashlib.sha256(buffers[p]).hexdigest()==d for p,d in PINS.items())
h={'__name__':'reviewed_author_guard_only','__file__':str(AUTHOR/'test_provider_plan.py')}
exec(compile(buffers[AUTHOR/'test_provider_plan.py'],'retained author I/O guard','exec',dont_inherit=True,optimize=0),h)
cases=[];facts={}
def good(label,call):call();cases.append({'case':label,'expected':'consistent_or_source_fact','passed':True})
def bad(label,call):
 try:call()
 except ns['PlanError']:cases.append({'case':label,'expected':'PlanError','passed':True});return
 raise AssertionError('not refused: '+label)
def need(v):assert v
wire=h['wire'];change=h['replace_at']
with h['pure_only']():
 ns={};factory={}
 exec(compile(buffers[AUTHOR/'provider_plan.py'],'exact provider validator','exec',dont_inherit=True,optimize=0),ns)
 exec(compile(buffers[AUTHOR/'fixture_factory.py'],'exact synthetic factory','exec',dont_inherit=True,optimize=0),factory)
 frontier_raw=buffers[E/'native-explicit-e7-source-design-v18/source-frontier.json'];frontier=json.loads(frontier_raw)
 plan,blobs=factory['make_fixture'](frontier,{'frontier':ns['FRONTIER_SHA256'],'root':ns['ROOT_DESIGN_SHA256'],'cache':ns['CACHE_CLARIFICATION_SHA256']})
 validate=ns['validate_plan'];raw=wire(plan)
 result=validate(frontier_raw,raw,blobs)
 good('complete baseline preserves every false authority output',lambda:need(result['supplied_plan_consistent']is True and all(result[k]is False for k in ns['FALSE_OUTPUT_KEYS'])))
 facts['baseline_result']=result

 # Independent set-based reference computation, separate from the worklist implementation.
 graph={'NativeExplicitAuditV1':ns['source_imports'](frontier['effective_root_imports'])}
 graph.update({name:ns['source_imports'](node['ordered_imports'])for name,node in frontier['nodes'].items()if name!='NativeExplicitAuditV1'})
 def reference_meta(graph,root):
  reached={root}
  while True:
   new=reached|{child for name in reached for child,_,_,_ in graph[name]}
   if new==reached:break
   reached=new
  meta={child for name in reached for child,_,edge_meta,_ in graph[name]if edge_meta}
  while True:
   new=meta|{child for name in meta for child,_,_,_ in graph[name]}
   if new==meta:break
   meta=new
  return reached,meta
 reached,meta=reference_meta(graph,'NativeExplicitAuditV1')
 good('independent set fixed point covers all2961 nodes and2447 meta nodes',lambda:need(len(reached)==2961 and len(meta)==2447 and result['meta_true_nodes']==len(meta)))
 good('independent meta set agrees at every frozen imported node',lambda:need(all((name in meta)==node['needsIRTrans']for name,node in frontier['nodes'].items())))
 facts['independent_meta_true_names_sha256']=hashlib.sha256(wire(sorted(meta))).hexdigest()
 tree=ast.parse(buffers[AUTHOR/'provider_plan.py']);function=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='validate_plan')
 start=next(i for i,n in enumerate(function.body)if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='reached'for t in n.targets))
 selected=function.body[start:-1];assert isinstance(function.body[-1],ast.Return)
 selected_ast=ast.Module(body=selected,type_ignores=[])
 facts['selected_meta_ast_sha256']=hashlib.sha256(ast.dump(selected_ast,include_attributes=False).encode()).hexdigest()
 compiled=compile(selected_ast,'exact validator meta worklist AST','exec',dont_inherit=True,optimize=0)
 def run_meta(g,expected):
  env={'graph':g,'root_name':'Root','expected':expected,'collections':collections,'need':ns['need']}
  exec(compiled,env);return env['reached']
 for first in(False,True):
  for second in(False,True):
   for tail in(False,True):
    g={'Root':[('A',False,first,False),('B',True,second,False)],'A':[('C',False,False,True)],
       'B':[('C',True,False,False)],'C':[('D',False,tail,False)],'D':[]}
    _,truth=reference_meta(g,'Root');expected={k:{'meta':k in truth}for k in g if k!='Root'}
    good('meta diamond '+repr((first,second,tail)),lambda g=g,e=expected,t=truth:need({k for k,v in run_meta(g,e).items()if v}==t))
    wrong=copy.deepcopy(expected);wrong['D']['meta']=not wrong['D']['meta']
    bad('meta diamond wrong downstream result '+repr((first,second,tail)),lambda g=g,e=wrong:run_meta(g,e))
 g={'Root':[('A',False,False,False)],'A':[],'Orphan':[]}
 bad('selected meta algorithm independently rejects incomplete root coverage',lambda:run_meta(g,{'A':{'meta':False},'Orphan':{'meta':False}}))

 # Every actual claim remains false even when all14800 supplied files are empty.
 empty_blobs={key:b''for key in blobs};empty_plan=dict(plan);empty_rows=[];empty_sha=hashlib.sha256(b'').hexdigest()
 for row in plan['modules']:
  newrow=dict(row)
  for group in('oleanParts','irParts'):
   newparts=[]
   for part in row[group]:
    p=dict(part,byteCount=0,sha256=empty_sha,rereadSha256=empty_sha)
    for key in('identityBefore','identityOpen','identityAfter'):p[key]=dict(part[key],size=0)
    newparts.append(p)
   newrow[group]=newparts
  empty_rows.append(newrow)
 empty_plan.update(modules=empty_rows,counts=dict(plan['counts'],totalBlobBytes=0),supplierClaims=dict.fromkeys(plan['supplierClaims'],True))
 empty_result=validate(frontier_raw,wire(empty_plan),empty_blobs)
 good('all14800 fabricated empty artifacts and success claims remain unauthenticated',lambda:need(empty_result['supplied_plan_consistent']is True and empty_result['supplied_blob_bytes_checked']==0 and all(empty_result[k]is False for k in ns['FALSE_OUTPUT_KEYS'])))
 facts['all_empty_fabricated_result']=empty_result
 ir_header={'isModule':True,'imports':[{'module':['Unrelated','Synthetic'],'isExported':False,'isMeta':True,'importAll':False}]}
 alternate=change(plan,['modules',0,'irParts',1,'header'],ir_header)
 alternate=change(alternate,['supplierClaims'],dict.fromkeys(plan['supplierClaims'],True))
 ir_result=validate(frontier_raw,wire(alternate),blobs)
 good('optional IR body assertion cannot authenticate producer or compiled correspondence',lambda:need(ir_result['supplied_plan_consistent']is True and ir_result['IR_headers_required_source_equal']is False and all(ir_result[k]is False for k in ns['FALSE_OUTPUT_KEYS'])))
 facts['optional_ir_header_scope']='Only the three olean headers are source-equal. The generic supplied_header_fields_match_source output must be interpreted with IR_headers_required_source_equal=false and the documented contract.'

 # Distinctness and dependency groups must hold across modules, not merely within a module.
 first=plan['modules'][0]['oleanParts'][0];last_index=len(plan['modules'])-1;last=plan['modules'][last_index]['irParts'][1]
 alias=dict(last)
 for key in('identityBefore','identityOpen','identityAfter'):alias[key]=dict(last[key],dev=first[key]['dev'],ino=first[key]['ino'])
 bad('far-end cross-module inode alias',lambda:validate(frontier_raw,wire(change(plan,['modules',last_index,'irParts',1],alias)),blobs))
 for prior in([first['blobId']],[last['blobId']],[],[plan['modules'][last_index]['irParts'][0]['blobId']]*2):
  bad('last IR region group refuses unrelated/self/empty/duplicate '+repr(prior),lambda p=prior:validate(frontier_raw,wire(change(plan,['modules',last_index,'irParts',1,'priorRegions'],p)),blobs))
 for key in('dev','ino','mode','nlink','size','mtimeNs','ctimeNs'):
  bad('last role after-identity strict Boolean '+key,lambda key=key:validate(frontier_raw,wire(change(plan,['modules',last_index,'irParts',1,'identityAfter',key],True)),blobs))
 for group,index in(('oleanParts',0),('oleanParts',1),('oleanParts',2),('irParts',0),('irParts',1)):
  bad('last module companion interval mismatch '+group+str(index),lambda g=group,i=index:validate(frontier_raw,wire(change(plan,['modules',last_index,g,i,'intervalId'],'d'*64)),blobs))
 for name in('actual_provider_authenticated','compiled_correspondence_complete','proof_acceptance','sourceAuditComplete','kernelAccepted'):
  bad('closed module rejects authority field '+name,lambda n=name:validate(frontier_raw,wire(change(plan,['modules',0],dict(plan['modules'][0],**{n:True}))),blobs))

 for raw_json in(b'{"a":{"x":1,"x":2}}',b'[1.0]',b'[-0.0]',b'[1e0]',b'[Infinity]',b'[-Infinity]',b'{}[]',b'\xef\xbb\xbf{}'):
  bad('strict JSON adversarial '+repr(raw_json),lambda raw_json=raw_json:ns['parse_json'](raw_json,1024,'review fixture'))
 for name in(['Pkg',1],['Pkg',True],['Pkg',None],['Pkg','..'],['Pkg','A\\B'],['Pkg','A.B'],['Pkg','\ud800']):
  bad('structural name adversarial '+repr(name),lambda name=name:ns['module_name'](name,'review fixture'))
 for path in('/','//x','/x/','/x/./y','/x/../y','/x\\y','relative','/\x00'):
  bad('normalized absolute path adversarial '+repr(path),lambda path=path:ns['absolute_path'](path,'review fixture'))
 class EvilBytes(bytes):
  def __len__(self):raise AssertionError('caller length callback invoked')
 class EvilString(str):
  def encode(self,*a,**kw):raise AssertionError('caller string callback invoked')
 class EvilMap(dict):
  def __len__(self):raise AssertionError('caller map length callback invoked')
 bad('raw bytes subclass callback refused',lambda:ns['parse_json'](EvilBytes(b'{}'),1024,'review fixture'))
 bad('frontier bytes subclass callback refused',lambda:ns['load_source'](EvilBytes(frontier_raw)))
 bad('string subclass callback refused',lambda:ns['module_name']([EvilString('Pkg')],'review fixture'))
 bad('blob-map subclass callback refused',lambda:validate(frontier_raw,raw,EvilMap(blobs)))
 def closed(value):
  if type(value)is dict:
   return (value.get('type')!='object'or(value.get('additionalProperties')is False and set(value.get('required',[]))==set(value.get('properties',{}))))and all(closed(v)for v in value.values())
  if type(value)is list:return all(closed(v)for v in value)
  return True
 good('all declared schema objects closed and required fields complete',lambda:need(closed(json.loads(buffers[AUTHOR/'schema.json']))))
 good('validator imports restricted to four pure stdlib modules',lambda:need(all(isinstance(n,ast.Import)and{a.name for a in n.names}<={'collections','hashlib','json','re'}for n in tree.body if isinstance(n,(ast.Import,ast.ImportFrom)))))
 good('validator has no file/environment/process/dynamic-code calls',lambda:need(not any(isinstance(n,ast.Call)and ast.unparse(n.func)in{'open','exec','eval','compile','__import__','getattr','os.getenv','os.environ','subprocess.run','subprocess.Popen'}for n in ast.walk(tree))))
 good('I/O guard observed no attempted operation',lambda:need(h['DENIED']==[]))
for p,digest in PINS.items():assert hashlib.sha256(p.read_bytes()).hexdigest()==digest
with(HERE/'independent-test-results-v1.json').open('x')as f:
 json.dump({'schema':'e7_provider_plan_independent_pure_results_v1','cases':cases,'total':len(cases),'passed':len(cases),
     'positive_or_source_fact':sum(c['expected']=='consistent_or_source_fact'for c in cases),'refusal':sum(c['expected']=='PlanError'for c in cases),
     'facts':facts,'checked_inputs':{str(p.relative_to(ROOT)):d for p,d in PINS.items()},
     'guarded_operation_attempts':h['DENIED'],'only_supplied_synthetic_bytes':True,
     'actual_provider_authenticated':False,'compiled_correspondence_complete':False,'actual_compiler_or_supplier_executed':False,
     'proof_acceptance':False,'runtime_acceptance':False,'full_port_complete':False},f,sort_keys=True,indent=2,allow_nan=False);f.write('\n')
print(json.dumps({'cases':len(cases),'passed':len(cases),'positive_or_source_fact':sum(c['expected']=='consistent_or_source_fact'for c in cases),
                  'refusal':sum(c['expected']=='PlanError'for c in cases),'actual_provider_access':False}))
