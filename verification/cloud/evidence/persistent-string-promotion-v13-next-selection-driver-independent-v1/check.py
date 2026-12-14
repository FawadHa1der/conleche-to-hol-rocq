"""Independent pure driver-stage check; generated driver is never executed/written."""
import ast,builtins,copy,hashlib,io,json,os
from pathlib import Path
from unittest.mock import patch
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
D=E/'persistent-string-promotion-boundary-selection-v11-draft'
O=E/'persistent-string-promotion-v13-next-selection-source-v1'
HERE=E/'persistent-string-promotion-v13-next-selection-driver-independent-v1'
SOURCE={'path':str(O/'driver.draft01.py'),'sha256':'aa4cd4168912fed092d74d610d6ede943490f9fbebd482fda865981a2d040eaf'}
ROOT={'path':str(C/'persistent-string-promotion-v13-selection-planner-root-source-review-v2.json'),'sha256':'bbdcf3cabf7161117a74dc456f8907d8f24ef26437a0156f17b6d48be38ec445'}
PEER={'path':str(D/'assembler-independent-v1/review.json'),'sha256':'29c5589cc11bd232194af8eef8c5f1725e99cc1b14195e0039881146d9ab2699'}
FALSE={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
pins={};checks=[];rejections=[]
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(v):return (json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def ck(v,label):
 if not v:raise AssertionError(label)
 checks.append(label)
def reject(fn,label):
 try:fn()
 except (ValueError,TypeError,KeyError):checks.append('reject: '+label);rejections.append(label)
 else:raise AssertionError('accepted '+label)
def read(ref):
 p,h=ref['path'],ref['sha256'];ck(p.startswith(str(C)+'/'),'metadata domain '+p)
 b=Path(p).read_bytes();ck(sha(b)==h,'metadata hash '+p);ck(p not in pins or pins[p]==h,'metadata consistency '+p);pins[p]=h;return b
def ref(p,b):return {'path':p,'sha256':sha(b)}
def deny(*a,**k):raise AssertionError('pure builder attempted external observation')
def guard(fn):
 with patch.object(builtins,'open',deny),patch.object(io,'open',deny),patch.object(os,'stat',deny),patch.object(os,'lstat',deny),patch.object(os,'system',deny),patch.object(os,'fork',deny):return fn()
source=read(SOURCE);tree=ast.parse(source)
full=read({'path':str(O/'build.draft03.py'),'sha256':'087c1d68b99a85766c0a03f0abae0d74f4e6f92575b2f3df120d132851fd9903'})
fulltree=ast.parse(full)
def definitions(tree):return {n.name:n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
defs=definitions(tree);olddefs=definitions(fulltree)
ck(len(defs)==21,'exact finite standalone 21 definitions')
for name,node in defs.items():ck(ast.dump(node,include_attributes=False)==ast.dump(olddefs[name],include_attributes=False),'unchanged reviewed helper '+name)
ck({k for k in defs if k.startswith('build_')}=={'build_static','build_driver'},'only static and driver generation APIs')
ck(all(k not in defs for k in ('_binder','build_binder','build_capture_builder','validate_resolved_declaration')),'later generation and resolved-selection APIs absent')
for n in ast.walk(tree):
 if isinstance(n,ast.Import):ck(all(x.name in {'ast','copy','datetime','hashlib','json','math','re'}for x in n.names),'pure module imports')
 if isinstance(n,ast.ImportFrom):ck(n.module=='pathlib'and [x.name for x in n.names]==['PurePosixPath'],'pure lexical path import')
 if isinstance(n,ast.Call):
  name=n.func.id if isinstance(n.func,ast.Name)else n.func.attr if isinstance(n.func,ast.Attribute)else ''
  ck(name not in {'open','read_bytes','read_text','write_bytes','write_text','stat','lstat','exists','exec','eval','compile','__import__','system','run','Popen','fork','unlink','mkdir','rename','replace','now','utcnow','time'},'no I/O/process/clock call '+str(n.lineno)+':'+name)
ns={'__name__':'independent_pure_driver_builder'};exec(compile(source,SOURCE['path'],'exec'),ns)
metadata={ns['FIXED'][k]['path']:read(ns['FIXED'][k])for k in ('plan','final_plan','configuration','declaration','template','proposal','freeze','planner','driver')}
static,_=guard(lambda:ns['build_static'](metadata))
for p,b in static.items():metadata[p]=read(ref(p,b))
metadata[ROOT['path']]=read(ROOT);metadata[PEER['path']]=read(PEER)
parameters={'schema':'promotion_v13_retry_driver_parameters_v1','planner_root':ROOT,'planner_peer':PEER,**FALSE}
original=metadata.copy();original_parameters=copy.deepcopy(parameters)
generated,report=guard(lambda:ns['build_driver'](parameters,metadata))
ck((generated,report)==guard(lambda:ns['build_driver'](parameters,metadata)),'deterministic driver buffers/report')
ck(metadata==original and parameters==original_parameters,'caller metadata and parameters unchanged')
target=str(D/'selection-resolution-source-v1/resolve.draft04.py')
ck(set(generated)=={target} and type(generated[target])is bytes,'exact one held driver buffer')
ck(report['root_records_issued']is False and all(report[k]is False for k in FALSE),'no root/runtime/proof authority')
ck(report['role_contract_remains_explicit_late_CLI_descriptor']is True,'actual role contract remains separate caller descriptor')
ck(set(report['checked_source_metadata'])==set(metadata),'only exact required fixed/current source metadata read')
ck(report['parameters']==parameters,'actual root and independent peer parameters retained exactly')

# Independently verify each intended literal change and every other byte/AST.
old=metadata[ns['FIXED']['driver']['path']];new=generated[target]
ot,nt=ast.parse(old),ast.parse(new)
names={'D','TEMPLATE','FIXED'}
def assignments(tree):return {n.targets[0].id:n for n in tree.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
oa,na=assignments(ot),assignments(nt)
ck(ast.dump(na['D'].value,include_attributes=False)==ast.dump(ast.parse("C/'evidence/persistent-string-promotion-boundary-selection-v11-draft'",mode='eval').body,include_attributes=False),'driver uses correct Path division for D11')
template_path=str(D/'configuration.pending.json');planner_path=str(D/'assembler-source-v1/planner.draft04.py')
ck(ast.literal_eval(na['TEMPLATE'].value)==ref(template_path,static[template_path]),'exact actual pending template literal')
oldconfig=json.loads(metadata[ns['FIXED']['configuration']['path']]);expected={k:v for k,v in oldconfig['pending_pre_selection_descriptors'].items()if k!='role_specific_pre_selection_static_contract'}
expected.update(selection_assembler_source=ref(planner_path,static[planner_path]),selection_assembler_source_root=ROOT,selection_assembler_source_peer=PEER)
ck(ast.literal_eval(na['FIXED'].value)==expected,'exact five FIXED descriptors with only three planner entries changed')
def masked(raw,nodes):
 lines=raw.splitlines(keepends=True);ranges=[]
 for name in names:
  n=nodes[name].value;a=sum(map(len,lines[:n.lineno-1]))+n.col_offset;b=sum(map(len,lines[:n.end_lineno-1]))+n.end_col_offset;ranges.append((a,b,('<'+name+'>').encode()))
 for a,b,replacement in sorted(ranges,reverse=True):raw=raw[:a]+replacement+raw[b:]
 return raw
ck(masked(old,oa)==masked(new,na),'every driver byte outside D/TEMPLATE/FIXED values conserved')
for nodes in (oa,na):
 for name in names:nodes[name].value=ast.Constant(value='reviewed-slot-'+name)
ck(ast.dump(ot,include_attributes=False)==ast.dump(nt,include_attributes=False),'entire remaining driver AST conserved')
for name in definitions(ot):ck(ast.get_source_segment(old.decode(),definitions(ot)[name])==ast.get_source_segment(new.decode(),definitions(nt)[name]),'driver function bytes unchanged '+name)
ck(report['delta']=={'changed_assignments':['D','FIXED','TEMPLATE'],'all_other_module_AST_unchanged':True,'all_other_source_bytes_unchanged':True},'conservation report matches independently verified delta')

# Rehashed adversarial fixtures modify only in-memory records/parameters.
root_doc=json.loads(metadata[ROOT['path']]);peer_doc=json.loads(metadata[PEER['path']])
def trial(change=None,root_path=None,peer_path=None,root_raw=None,peer_raw=None):
 m=metadata.copy();root,peer=copy.deepcopy(root_doc),copy.deepcopy(peer_doc)
 if change:change(root,peer)
 pp=peer_path or PEER['path'];rp=root_path or ROOT['path'];pb=peer_raw if peer_raw is not None else enc(peer);pr=ref(pp,pb)
 root['independent_source_review']=pr
 rb=root_raw if root_raw is not None else enc(root);rr=ref(rp,rb)
 m[pp]=pb;m[rp]=rb
 pars={**parameters,'planner_root':rr,'planner_peer':pr}
 return guard(lambda:ns['build_driver'](pars,m))
for side in ('root','peer'):
 for key in ('source_review_passed',*FALSE):
  def change(root,peer,side=side,key=key):(root if side=='root'else peer).__setitem__(key,False if key=='source_review_passed'else True)
  reject(lambda change=change:trial(change),'rehashed '+side+' invalid '+key)
 def blocked(root,peer,side=side):(root if side=='root'else peer).__setitem__('blocking_findings',['blocked'])
 reject(lambda blocked=blocked:trial(blocked),'rehashed '+side+' unresolved blocker')
 for p in static:
  def missing(root,peer,side=side,p=p):del (root if side=='root'else peer)['checked_files'][p]
  reject(lambda missing=missing:trial(missing),'rehashed '+side+' missing required concrete pin '+p)
 def extra(root,peer,side=side):(root if side=='root'else peer)['checked_files'].__setitem__(str(HERE/'offline-fixture.json'),'a'*64)
 reject(lambda extra=extra:trial(extra),'rehashed '+side+' rejects offline audit map expansion')
 def wrong(root,peer,side=side):(root if side=='root'else peer)['checked_files'].__setitem__(planner_path,'0'*64)
 reject(lambda wrong=wrong:trial(wrong),'rehashed '+side+' wrong selected planner hash')
 reject(lambda side=side:trial(**{side+'_path':target}),'rehashed '+side+' cannot alias held driver output')
 reject(lambda side=side:trial(**{side+'_path':ns['TARGETS']['capture']}),'rehashed '+side+' cannot alias later capture builder output')
 reject(lambda side=side:trial(**{side+'_path':str(D/'source-resolution-observation-v1/review.json')}),'rehashed '+side+' cannot alias future source observation output')
 reject(lambda side=side:trial(**{side+'_path':'/tmp/foreign-review.json'}),'rehashed '+side+' foreign source metadata path')
for p in (*static,ROOT['path'],PEER['path'],ns['FIXED']['driver']['path']):
 missing=metadata.copy();del missing[p]
 reject(lambda missing=missing:guard(lambda:ns['build_driver'](parameters,missing)),'required driver metadata omission '+p)
for side in ('root','peer'):
 for value,label in ((b'{"x":1,"x":2}','duplicate key'),(b'{"x":NaN}','nonfinite JSON'),(b'{"x":1e999}','overflow JSON')):
  reject(lambda side=side,value=value:trial(**{side+'_raw':value}),'rehashed '+side+' '+label)
reject(lambda:trial(lambda root,peer:root.__setitem__('issuer','peer')),'foreign root issuer')
badroot=copy.deepcopy(root_doc);badroot['independent_source_review']={**PEER,'sha256':'0'*64}
reject(lambda:trial(root_raw=enc(badroot)),'rehashed root with incorrect exact peer join')
reject(lambda:trial(root_path=PEER['path']),'same root/peer source record path')
for pars,label in (({**parameters,'unexpected':1},'unknown parameter'),({**parameters,'proof_acceptance':True},'authority parameter'),({**parameters,'schema':'other'},'foreign schema')):
 reject(lambda pars=pars:guard(lambda:ns['build_driver'](pars,metadata)),label)

result={'schema':'promotion_v13_retry_driver_stage_independent_review_v1','issuer':'independent-source-review-agent','source_review_passed':True,'blocking_findings':[],'source':SOURCE,'actual_parameters':parameters,'checked_files':{SOURCE['path']:SOURCE['sha256']},'offline_checked_source_metadata':dict(sorted(pins.items())),'check_count':len(checks),'semantic_rejection_count':len(rejections),'checks':checks,'semantic_rejections':rejections,'held_driver':{**ref(target,new),'bytes':len(new)},'only_D_TEMPLATE_FIXED_values_changed':True,'all_driver_function_bytes_conserved':True,'only_three_planner_descriptors_changed':True,'downstream_root_peer_preserved':True,'role_contract_remains_explicit_later_input':True,'actual_driver_placement_performed':False,'actual_driver_or_provider_or_consumer_executed':False,'payload_stat_or_absence_observed':False,'concrete_driver_source_clearance_issued':False,'later_binder_capture_generation_cleared':False,'scope':'Standalone pure driver-source generator only; actual driver source requires separate post-placement review. The complete original resolution/stat algorithm is unchanged and was not executed.',**FALSE}
raw=enc(result)
with (HERE/'review.json').open('xb')as f:f.write(raw)
print(json.dumps({'review':str(HERE/'review.json'),'sha256':sha(raw),'checks':len(checks),'semantic_rejections':len(rejections),'held_driver':result['held_driver'],'source_only':True,**FALSE},sort_keys=True))
