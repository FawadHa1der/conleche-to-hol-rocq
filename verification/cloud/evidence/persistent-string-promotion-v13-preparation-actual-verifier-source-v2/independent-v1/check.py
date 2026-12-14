"""Independent literal conservation and pure helper checks; never call verify or a reader."""
import ast,builtins,contextlib,copy,hashlib,io,json,os,subprocess,time
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';O=E/'persistent-string-promotion-v13-preparation-actual-verifier-source-v2';OUT=O/'independent-v1'
SOURCE={'path':str(O/'verifier.draft01.py'),'sha256':'7026722e6c47ad1639bd3d84c267680e97f88fec19c237502f6a88addafa9a97'}
BASE={'path':str(E/'persistent-string-promotion-v13-preparation-actual-verifier-source-v1/verifier.draft02.py'),'sha256':'fd55952c5cadab0c17c5a2a07a3cb162dbab505f56fca0394684a2e95c28e10d'}
INVENTORY={'path':str(E/'persistent-string-promotion-v13-preparation-actual-verifier-retarget-plan-v2/independent-inventory-v1/inventory.json'),'sha256':'89b136d7acde127118833bc524d579306ad16d10b02ec43e5e57f268b4c20448'}
CONSERVATION={'path':str(O/'conservation.json'),'sha256':'d6d99159ae596920b4092a39cba3db109234ebebdbf12e1130ac9ac519b8178b'}
ISSUERROOT={'path':str(C/'persistent-string-promotion-v13-capture-issuer-root-source-review-v2.json'),'sha256':'20d0a340f66204ccc07921821db78696e672ec73d8cd82e69fa1a46e79bc4a0b'}
seen={};checks=[];negative=[]
def ck(label,value):
 assert value,label;checks.append(label)
def read(d):
 b=Path(d['path']).read_bytes();ck('exact source/metadata hash '+d['path'],hashlib.sha256(b).hexdigest()==d['sha256']);seen[d['path']]={'sha256':d['sha256'],'bytes':len(b)};return b
a=read(BASE);b=read(SOURCE);plan=json.loads(read(INVENTORY));conservation=json.loads(read(CONSERVATION));ta=ast.parse(a);tb=ast.parse(b)
def assignment(t,name):return next(n.value for n in t.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id==name)
oldfixed=ast.literal_eval(assignment(ta,'FIXED'));newfixed=ast.literal_eval(assignment(tb,'FIXED'));expected=dict(plan['unchanged_fixed_pins']);mapping={}
for row in plan['fixed_pin_changes']:
 old,new=row['old'],row['new'];new=ISSUERROOT if new['path']is None else new
 expected[new['path']]=new['sha256'];mapping[old['path']]=new['path'];mapping[old['sha256']]=new['sha256']
ck('exact18 current fixed map with five unchanged and13 retargeted',newfixed==expected and len(newfixed)==18 and all(newfixed[p]==h for p,h in plan['unchanged_fixed_pins'].items()))
for p,h in newfixed.items():read({'path':p,'sha256':h})
for row in plan['non_FIXED_relative_path_literal_changes']+plan['numeric_literal_changes']:mapping[row['old']]=row['new']
mapping.update(plan['census_label_changes']);mapping['proposed_runtime_checked_files']='checked_files'
deltas=[];oldnodes=[];newnodes=[]
def compare(x,y):
 if isinstance(x,ast.Constant)and isinstance(y,ast.Constant):
  if type(x.value)is not type(y.value)or x.value!=y.value:
   ck('authorized exact literal '+str(x.lineno),x.value in mapping and type(mapping[x.value])is type(y.value)and mapping[x.value]==y.value)
   deltas.append({'old':x.value,'new':y.value,'old_line':x.lineno,'new_line':y.lineno});oldnodes.append(x);newnodes.append(y)
  return
 assert type(x)is type(y),'AST type changed'
 if isinstance(x,ast.AST):
  assert x._fields==y._fields
  for field in x._fields:compare(getattr(x,field),getattr(y,field))
 elif isinstance(x,list):
  assert len(x)==len(y),'AST list cardinality changed'
  for u,v in zip(x,y):compare(u,v)
 else:assert x==y,'nonliteral AST field changed'
compare(ta,tb);ck('exact54 literal replacements',len(deltas)==54)
def masked(raw,nodes):
 offsets=[0]
 for line in raw.splitlines(keepends=True):offsets.append(offsets[-1]+len(line))
 for n in sorted(nodes,key=lambda n:(n.lineno,n.col_offset),reverse=True):
  x=offsets[n.lineno-1]+n.col_offset;y=offsets[n.end_lineno-1]+n.end_col_offset;raw=raw[:x]+b'__AUTHORIZED_LITERAL__'+raw[y:]
 return raw
ck('every byte outside54 literal spans unchanged',masked(a,oldnodes)==masked(b,newnodes))
fa={n.name:n for n in ta.body if isinstance(n,ast.FunctionDef)};fb={n.name:n for n in tb.body if isinstance(n,ast.FunctionDef)}
ck('exact five-function API unchanged',set(fa)==set(fb)=={'descriptor','validate_parameters','acceptance_domain','metadata_domain','verify'})
for name in ('descriptor','validate_parameters','metadata_domain'):ck('unchanged function source bytes '+name,ast.get_source_segment(a.decode(),fa[name])==ast.get_source_segment(b.decode(),fb[name]))
ck('one explicit source-peer schema-key change',sum(row['old']=='proposed_runtime_checked_files'and row['new']=='checked_files'for row in deltas)==1)
# Load only the reviewed pure function definitions and constants; no module-level verifier call exists.
ck('no top-level runtime or verifier call',all(isinstance(x,(ast.Import,ast.ImportFrom,ast.Assign,ast.FunctionDef))or isinstance(x,ast.Expr)and isinstance(x.value,ast.Constant)and isinstance(x.value.value,str)for x in tb.body))
ns={'__name__':'_independent_retry_verifier_helpers'};exec(compile(b,SOURCE['path'],'exec'),ns)
verify_calls=[];guard_hits=[]
def never_verify(*args,**kwargs):verify_calls.append(True);raise AssertionError('verify is forbidden in helper tests')
ns['verify']=never_verify
@contextlib.contextmanager
def guard():
 saved=[]
 def deny(*args,**kwargs):guard_hits.append(True);raise RuntimeError('helper attempted I/O, clock, process, or execution')
 for obj,name in [(builtins,'open'),(builtins,'exec'),(builtins,'eval'),(builtins,'compile'),(io,'open'),(os,'open'),(os,'stat'),(os,'lstat'),(os,'scandir'),(os,'mkdir'),(subprocess,'run'),(subprocess,'Popen'),(time,'time')]:saved.append((obj,name,getattr(obj,name)));setattr(obj,name,deny)
 try:yield
 finally:
  for obj,name,value in reversed(saved):setattr(obj,name,value)
def rejects(label,fn,contains=None):
 try:fn()
 except ValueError as ex:
  if contains is not None:assert contains in str(ex),(label,str(ex),contains)
  checks.append(label);negative.append({'case':label,'message':str(ex)});return
 raise AssertionError('accepted '+label)
# These descriptors are explicitly fictional helper fixtures, not future evidence.
parameters={'schema':'promotion_v13_preparation_actual_metadata_parameters_v1','anchors':{k:{'path':p,'sha256':'1'*64}for k,p in ns['ANCHOR_PATHS'].items()},'observed_big_bytes':{p:0 for p in ns['BIG_PATHS']},'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
expectedanchors={k:v['path']for k,v in plan['future_parameters']['six_required_actual_anchor_descriptors'].items()}
with guard():
 ck('six retargeted anchor paths exact',ns['ANCHOR_PATHS']==expectedanchors)
 ck('four retargeted size-exception paths exact',ns['BIG_PATHS']==set(plan['future_parameters']['four_required_actual_observed_byte_lengths']))
 ck('D staysbindings-v10',str(ns['D'])==str(E/'persistent-string-promotion-boundary-bindings-v10'))
 ck('valid fictitious helper shape accepted without verifier',ns['validate_parameters'](parameters)==(parameters['anchors'],parameters['observed_big_bytes']))
 for q in range(27):
  domain=ns['acceptance_domain'](q);full=ns['metadata_domain'](parameters,{'collections':[None]*q})
  ck('acceptance27+q exact count q='+str(q),len(domain)==27+q)
  ck('all exact poll paths q='+str(q),{str(ns['L']/('poll-%03d.json'%i))for i in range(1,q+1)}<=domain)
  ck('domain exact finite union q='+str(q),full==set(ns['FIXED'])|set(ns['ANCHOR_PATHS'].values())|domain|{str(ns['L']/'resource-observation.json')})
  ck('metadata37+q cardinality q='+str(q),len(full)==37+q)
  ck('all four observed artifacts remain in domain q='+str(q),set(ns['BIG_PATHS'])<=full)
  ck('no foreign or old selection/source path q='+str(q),all(p.startswith(str(C)+'/')and '/boundary-selection-v10-draft/'not in p and '/boundary-preparation-source-v9/'not in p for p in full))
 for q in (-1,27,True,False,0.0,None,'0'):
  rejects('acceptance bad poll '+repr(q),lambda q=q:ns['acceptance_domain'](q),'poll count')
 for coll in (None,[],{}, {'collections':None},{'collections':()},{'collections':'x'}):
  rejects('bad collection shape '+repr(coll),lambda coll=coll:ns['metadata_domain'](parameters,coll),'collection list')
 rejects('metadata q27',lambda:ns['metadata_domain'](parameters,{'collections':[None]*27}),'poll count')
 for key in parameters:
  bad=copy.deepcopy(parameters);del bad[key];rejects('missing parameter '+key,lambda bad=bad:ns['validate_parameters'](bad),'closed verifier parameters')
 bad=copy.deepcopy(parameters);bad['extra']=None;rejects('extra parameter',lambda:ns['validate_parameters'](bad),'closed verifier parameters')
 bad=copy.deepcopy(parameters);bad['schema']='wrong';rejects('wrong schema',lambda:ns['validate_parameters'](bad),'parameter schema')
 for flag in ('execution_authorization','proof_acceptance','full_port_complete'):
  for v in (True,0,None):
   bad=copy.deepcopy(parameters);bad[flag]=v;rejects('bad flag '+flag+' '+repr(v),lambda bad=bad:ns['validate_parameters'](bad),'no authority')
 for key in parameters['anchors']:
  bad=copy.deepcopy(parameters);del bad['anchors'][key];rejects('missing anchor '+key,lambda bad=bad:ns['validate_parameters'](bad),'exact future anchors')
  bad=copy.deepcopy(parameters);bad['anchors'][key]['path']=str(C/'wrong-anchor.json');rejects('wrong anchor path '+key,lambda bad=bad:ns['validate_parameters'](bad),'fixed future anchor path')
  bad=copy.deepcopy(parameters);bad['anchors'][key]['sha256']='f'*63;rejects('short anchor digest '+key,lambda bad=bad:ns['validate_parameters'](bad),'metadata SHA256')
 bad=copy.deepcopy(parameters);bad['anchors']['extra']={'path':str(C/'extra.json'),'sha256':'0'*64};rejects('extra anchor',lambda:ns['validate_parameters'](bad),'exact future anchors')
 for p in parameters['observed_big_bytes']:
  bad=copy.deepcopy(parameters);del bad['observed_big_bytes'][p];rejects('missing size '+p,lambda bad=bad:ns['validate_parameters'](bad),'four exact observed size exceptions')
  for v in (-1,32*2**20+1,True,0.0,None):
   bad=copy.deepcopy(parameters);bad['observed_big_bytes'][p]=v;rejects('invalid exact size '+p+' '+repr(v),lambda bad=bad:ns['validate_parameters'](bad),'four exact observed size exceptions')
  ok=copy.deepcopy(parameters);ok['observed_big_bytes'][p]=32*2**20;ck('32MiB inclusive helper boundary '+p,ns['validate_parameters'](ok)[1][p]==32*2**20)
 bad=copy.deepcopy(parameters);bad['observed_big_bytes'][str(C/'extra.json')]=0;rejects('extra observed-size path',lambda:ns['validate_parameters'](bad),'four exact observed size exceptions')
 for d in (None,[],{}, {'path':str(C/'ok.json'),'sha256':'0'*64,'extra':False}):rejects('descriptor closed shape '+repr(d),lambda d=d:ns['descriptor'](d),'closed metadata descriptor')
 for p in ('relative.json','/tmp/foreign.json',str(C)+'/../escape.json',str(C)+'/double//slash.json',str(C/'secret.env'),str(C)+'/.env',str(C)+'/x\\y',str(C)+'/x\x00y'):
  rejects('descriptor bad path '+repr(p),lambda p=p:ns['descriptor']({'path':p,'sha256':'0'*64}),'canonical finite metadata path')
 for h in ('F'*64,'f'*63,'g'*64,None,0):rejects('descriptor bad SHA '+repr(h),lambda h=h:ns['descriptor']({'path':str(C/'valid.json'),'sha256':h}),'metadata SHA256')
ck('no forbidden verifier call',not verify_calls);ck('no helper guard violation',not guard_hits)
report={'schema':'promotion_v13_retry_actual_verifier_independent_source_review_v1','selected_source':SOURCE,'baseline_source':BASE,'retarget_inventory':INVENTORY,'author_conservation':CONSERVATION,'source_review_passed':True,'blocking_findings':[],'checks':checks,'check_count':len(checks),'semantic_rejections':negative,'semantic_rejection_count':len(negative),'exact_literal_change_count':54,'literal_changes':deltas,'all_other_AST_and_source_bytes_unchanged':True,'fixed_pin_count':18,'all18_fixed_metadata_pins_reauthenticated':True,'five_preserved_and13_retargeted':True,'former_pending_dispatch_and_issuer_root_now_authenticated':True,'actual_issuer_root':ISSUERROOT,'pure_helpers_tested':['descriptor','validate_parameters','acceptance_domain','metadata_domain'],'q_domain_tested':list(range(27)),'six_anchor_hashes_remain_actual_future_requirements':True,'four_observed_lengths_remain_actual_future_requirements':True,'fictional_helper_descriptors_never_issued':True,'full11_closed24_strict_journal_history_budget_algorithms_unchanged':True,'filesystem_reader_implemented':False,'filesystem_reader_requirement':'A separately reviewed reader must authenticate and retain actual immutable metadata in the exact domain with the existing bounds and identity requirements. This source review creates no reader.','preserved_prior_failures':['old draft01 metadata-shadowing source and tests','retarget inventory initial manifest-field harness failure7c0def','actual-six static inspection harness failure641918'],'observed_offline_source_metadata':dict(sorted(seen.items())),'pure_helper_guard_violations':len(guard_hits),'verify_call_count':len(verify_calls),'full_actual_verification_attempted':False,'filesystem_reader_invoked':False,'future_actual_outputs_or_receipts_probed':False,'generated_operational_source_or_consumer_or_provider_executed':False,'actual_request_or_acceptance_issued':False,'physical_input_reread_or_stat_performed':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=OUT/'review.json';assert not p.exists();payload=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode();p.write_bytes(payload)
print(json.dumps({'review':str(p),'sha256':hashlib.sha256(payload).hexdigest(),'bytes':len(payload),'checks':len(checks),'semantic_rejections':len(negative),'literal_changes':54,'fixed_pins':18,'verify_calls':len(verify_calls),'guard_violations':len(guard_hits),'filesystem_reader_implemented':False,'full_port_complete':False},sort_keys=True))
