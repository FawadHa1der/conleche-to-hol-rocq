"""Offline pure driver source tests; fictional authority stays only in memory."""
import ast,copy,hashlib,json
from pathlib import Path
O=Path(__file__).parent.resolve();source=O/'driver.draft01.py';raw=source.read_bytes();fullraw=(O/'build.draft03.py').read_bytes()
assert hashlib.sha256(fullraw).hexdigest()=='087c1d68b99a85766c0a03f0abae0d74f4e6f92575b2f3df120d132851fd9903'
n={'__name__':'_standalone_driver_tests'};exec(compile(raw,str(source),'exec'),n)
full={'__name__':'_prior_full_source_reference'};exec(compile(fullraw,str(O/'build.draft03.py'),'exec'),full)
checks=[];negative=[]
def check(label,value):
 if not value:raise AssertionError(label)
 checks.append(label)
def rejects(label,fn):
 try:fn()
 except Exception as e:checks.append(label);negative.append({'case':label,'exception':type(e).__name__,'message':str(e)});return
 raise AssertionError('accepted '+label)
for node in ast.parse(raw).body:
 if isinstance(node,(ast.FunctionDef,ast.ClassDef)):
  original=next(v for v in ast.parse(fullraw).body if type(v)is type(node)and v.name==node.name)
  check('exact tested full03 function/class '+node.name,ast.get_source_segment(raw.decode(),node)==ast.get_source_segment(fullraw.decode(),original))
check('later APIs absent',not({'build_binder','build_capture_builder','validate_resolved_declaration'}&set(n)))
metadata={v['path']:Path(v['path']).read_bytes()for v in n['FIXED'].values()};files,sr=n['build_static'](metadata);metadata.update(files);T=n['TARGETS'];enc=n['encode'];ref=n['ref'];F=n['FALSE'];pins={p:hashlib.sha256(b).hexdigest()for p,b in files.items()}
def authority(rootpath=None,peerpath=None,rootchange=None,peerchange=None):
 m=dict(metadata);pp=peerpath or str(O)+'/fictional-standalone-only/peer.json';rp=rootpath or str(O)+'/fictional-standalone-only/root.json';peer={'source_review_passed':True,'blocking_findings':[],'checked_files':dict(pins),**F};peer.update(peerchange or {});b=enc(peer);pr=ref(pp,b);m[pp]=b;root={'issuer':'root','source_review_passed':True,'blocking_findings':[],'checked_files':dict(pins),'independent_source_review':pr,**F};root.update(rootchange or {});b=enc(root);rr=ref(rp,b);m[rp]=b
 return {'schema':'promotion_v13_retry_driver_parameters_v1','planner_root':rr,'planner_peer':pr,**F},m
parameters,m=authority();files,report=n['build_driver'](parameters,m);expected,expectedreport=full['build_driver'](parameters,m)
check('exact held source matches tested full03 API',files==expected and report==expectedreport)
check('deterministic repeated held source',n['build_driver'](parameters,m)==(files,report))
check('sole exact driver source target',set(files)=={T['driver']})
check('all false authority and no root issuance',all(report[k]is False for k in F)and report['root_records_issued']is False)
baseline=metadata[n['FIXED']['driver']['path']];new=files[T['driver']];a=ast.parse(baseline);b=ast.parse(new)
for tree in(a,b):
 for node in tree.body:
  if isinstance(node,ast.Assign)and len(node.targets)==1 and isinstance(node.targets[0],ast.Name)and node.targets[0].id in ('D','TEMPLATE','FIXED'):node.value=ast.Constant(value='REVIEWED_SLOT')
check('all non-slot AST conserved',ast.dump(a,include_attributes=False)==ast.dump(b,include_attributes=False))
for node in ast.parse(baseline).body:
 if isinstance(node,(ast.FunctionDef,ast.ClassDef)):
  other=next(v for v in ast.parse(new).body if type(v)is type(node)and v.name==node.name)
  check('baseline entire body conserved '+node.name,ast.get_source_segment(baseline.decode(),node)==ast.get_source_segment(new.decode(),other))
for path in list(T.values())+[n['D']+'/source-resolution-observation-future/review.json',n['E']+'/persistent-string-promotion-boundary-preparation-v11/review.json',n['E']+'/persistent-string-promotion-boundary-preparation-root-launch-v11/review.json','/tmp/foreign.json',n['C']+'/../x.json']:
 for side in ('root','peer'):
  p,m=authority(rootpath=path if side=='root'else None,peerpath=path if side=='peer'else None);rejects('rehashed '+side+' invalid output/foreign ref '+path,lambda p=p,m=m:n['build_driver'](p,m))
for side in ('root','peer'):
 for field,value in [('source_review_passed',False),('blocking_findings',['test']),('execution_authorization',True),('proof_acceptance',True),('full_port_complete',True),('checked_files',{})]:
  p,m=authority(rootchange={field:value}if side=='root'else None,peerchange={field:value}if side=='peer'else None);rejects('rehashed '+side+' '+field,lambda p=p,m=m:n['build_driver'](p,m))
 extra=dict(pins);extra[n['FIXED']['declaration']['path']]=n['FIXED']['declaration']['sha256'];p,m=authority(rootchange={'checked_files':extra}if side=='root'else None,peerchange={'checked_files':extra}if side=='peer'else None);rejects(side+' must not select offline declaration through runtime map',lambda p=p,m=m:n['build_driver'](p,m))
p,m=authority(rootchange={'issuer':'peer'});rejects('root issuer required',lambda:n['build_driver'](p,m))
p,m=authority();p['planner_root']=p['planner_peer'];rejects('distinct root/peer paths required',lambda:n['build_driver'](p,m))
for field in parameters:
 bad=copy.deepcopy(parameters);del bad[field];rejects('missing stage parameter '+field,lambda bad=bad:n['build_driver'](bad,metadata))
for text in [b'{"x":1,"x":2}',b'{"x":NaN}',b'{"x":Infinity}',b'{"x":1e999}']:rejects('strict JSON '+text.decode(),lambda text=text:n['strict'](text))
ledger=n['Metadata']({});p=n['C']+'/fictional-never-read.json';ledger.claim(p,'1'*64);check('declared ledger separate from reads',ledger.checked=={});rejects('declared map conflict',lambda:ledger.claim(p,'2'*64))
forbidden={'open','read_bytes','read_text','write_bytes','write_text','lstat','stat','mkdir','iterdir','now','utcnow','exec','eval','prepare','materialize','create_owner','make_provider','main'};calls={v.func.attr if isinstance(v.func,ast.Attribute)else v.func.id if isinstance(v.func,ast.Name)else ''for v in ast.walk(ast.parse(raw))if isinstance(v,ast.Call)};check('no I/O clock runtime or consumer call',not(calls&forbidden))
result={'schema':'promotion_v13_retry_standalone_driver_source_tests_v1','source':ref(str(source),raw),'check_count':len(checks),'checks':checks,'semantic_rejection_count':len(negative),'rejections':negative,'source_tests_passed':True,'fictional_in_memory_authority_only':True,'actual_target_writes':False,'source_only':True,**F}
with(O/'driver-test-results.json').open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({k:v for k,v in result.items()if k not in ('checks','rejections')},sort_keys=True))
