"""Source/helper checks only; no full actual verifier or consumer invocation."""
import ast,copy,hashlib,json,math
from pathlib import Path
O=Path(__file__).parent;source=O/'verifier.draft02.py';raw=source.read_bytes();ns={'__name__':'_source_test_inert'};exec(compile(raw,str(source),'exec'),ns)
checks=[]
def check(label,v):
 if not v:raise AssertionError(label)
 checks.append(label)
def rejects(label,f):
 try:f()
 except(Exception):checks.append(label);return
 raise AssertionError('accepted '+label)
false={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
parameters={'schema':'promotion_v13_preparation_actual_metadata_parameters_v1','anchors':{k:{'path':p,'sha256':'0'*64}for k,p in ns['ANCHOR_PATHS'].items()},'observed_big_bytes':{p:1 for p in ns['BIG_PATHS']},**false}
check('closed fictional parameters accepted for planning',ns['validate_parameters'](parameters)==(parameters['anchors'],parameters['observed_big_bytes']))
for q in range(27):
 domain=ns['acceptance_domain'](q);check('27+q cardinality '+str(q),len(domain)==27+q)
 check('exact sequential poll membership '+str(q),{p for p in domain if '/poll-'in p}=={str(ns['L']/('poll-%03d.json'%i))for i in range(1,q+1)})
 check('planner explicit union '+str(q),ns['metadata_domain'](parameters,{'collections':[{}]*q})==set(ns['FIXED'])|set(ns['ANCHOR_PATHS'].values())|domain|{str(ns['L']/'resource-observation.json')})
for value in [True,None,-1,27,1.0,'1']:rejects('invalid q '+repr(value),lambda value=value:ns['acceptance_domain'](value))
for k in parameters:
 bad=copy.deepcopy(parameters);del bad[k];rejects('missing parameter '+k,lambda bad=bad:ns['validate_parameters'](bad))
for k in false:
 bad=copy.deepcopy(parameters);bad[k]=True;rejects('authority '+k,lambda bad=bad:ns['validate_parameters'](bad))
for k in ns['ANCHOR_PATHS']:
 bad=copy.deepcopy(parameters);bad['anchors'][k]['path']+='.other';rejects('wrong fixed path '+k,lambda bad=bad:ns['validate_parameters'](bad))
 bad=copy.deepcopy(parameters);bad['anchors'][k]['sha256']='F'*64;rejects('bad SHA '+k,lambda bad=bad:ns['validate_parameters'](bad))
for value in [True,None,-1,32*2**20+1,1.0]:
 bad=copy.deepcopy(parameters);bad['observed_big_bytes'][next(iter(ns['BIG_PATHS']))]=value;rejects('invalid exact size '+repr(value),lambda bad=bad:ns['validate_parameters'](bad))
for metadata in [None,[],{'/tmp/payload':bytearray(b'x')}]:rejects('nonimmutable metadata '+repr(metadata),lambda metadata=metadata:ns['verify'](parameters,metadata))
rejects('missing authenticated collection',lambda:ns['verify'](parameters,{}))
p=ns['ANCHOR_PATHS']['capture_collection'];rejects('wrong anchored collection digest',lambda:ns['verify'](parameters,{p:b'{}'}))
tree=ast.parse(raw);forbidden={'read_bytes','read_text','open','stat','lstat','mkdir','write_bytes','write_text','iterdir','rglob','now','utcnow','prepare','materialize','main','create_owner','make_provider'}
for node in ast.walk(tree):
 if isinstance(node,ast.Call):
  name=node.func.attr if isinstance(node.func,ast.Attribute)else(node.func.id if isinstance(node.func,ast.Name)else '')
  check('no I/O or runtime call '+str(node.lineno)+':'+name,name not in forbidden)
check('fixed18 sources',len(ns['FIXED'])==18)
for p,h in ns['FIXED'].items():check('fixed source SHA '+p,hashlib.sha256(Path(p).read_bytes()).hexdigest()==h)
old=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-independent-actual-v7/review-v2.py').read_text()
for name,start,end in [('strict','def strict(raw):','def ident(s):'),('inventory','IDENTITY=set(',"prepared=doc(D/'preparation-result.json')"),('bootstrap',"sourceargs=doc(A/'source-arguments.json')","check('capture request/provenance/terminal chronology'")]:
 expected=old[old.index(start):old.index(end)].replace('13200','15714').replace('1930776005','1879111469');check('literal fragment conservation '+name,(O/(name+'.fragment.py')).read_text()==expected)
 if name=='bootstrap':
  expected=expected.replace(";metadata=doc(A/'metadata-capture.json')",";captured_metadata=doc(A/'metadata-capture.json')").replace('len(metadata)','len(captured_metadata)').replace('for r in metadata','for r in captured_metadata').replace('zip(metadata,expected_meta)','zip(captured_metadata,expected_meta)').replace("metadata[0]['identity']","captured_metadata[0]['identity']")
 check('fragment included with only documented bootstrap variable rename '+name,'\n'.join(' '+x if x else ''for x in expected.splitlines())in raw.decode())
check('only pure function definitions and constants at module top',not any(isinstance(n,(ast.Expr,ast.For,ast.With))for n in tree.body[1:]))
result={'schema':'promotion_v13_actual_preparation_verifier_source_tests_v1','source':{'path':str(source),'sha256':hashlib.sha256(raw).hexdigest()},'check_count':len(checks),'checks':checks,'source_tests_passed':True,'full_actual_verification_attempted':False,'fictional_parameters_only':True,'actual_request_or_output_created':False,'actual_consumer_executed':False,**false}
with(O/'test-results-v2.json').open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'checks':len(checks),'source_sha256':result['source']['sha256'],'full_actual_verification_attempted':False,'full_port_complete':False},sort_keys=True))
