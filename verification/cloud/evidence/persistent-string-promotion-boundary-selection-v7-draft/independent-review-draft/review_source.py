"""Independent draft source/owned fixture checks; never call build, census or prepare."""
import ast,copy,datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';A=E/'persistent-string-promotion-boundary-selection-v7-draft';H=Path(__file__).parent
checked={};checks=[]
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and p.suffix in ('.json','.py','.md');b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or d==h,(p,d,h);checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(read(p,h))
def ck(v,m):
 if not v:raise AssertionError(m)
 checks.append(m)
def reject(label,fn):
 try:fn()
 except (ValueError,KeyError):checks.append('reject '+label)
 else:raise AssertionError('invalid selection accepted '+label)
source=read(A/'assemble.py','b3f7c8c1fdfa26159c0d2fa407c35f7b57961a10fcc43828b2dc223cb0dcb9a0');tree=ast.parse(source)
config=doc(A/'source-anchors.pending.json','49c9f69b1041f2c8bdc5079405894efdfeb5868ffff2af91082c3cd351d87019');author=doc(A/'source-checks.draft.json');read(A/'test_selection.py');read(A/'CONTRACT.md');doc(A/'source-checks-tool-collection.json')
ck(author['source_sha256']==checked[str(A/'assemble.py')]and author['check_count']==27,'same source and27 author owned checks inspected')
ck(author['selected_payload_bytes_read']is False and author['physical_leaf_stat_performed_by_tests']is False and author['actual_prepare_executed']is False,'author fictional scope retained')
nodes=[n for n in tree.body if not isinstance(n,ast.If)];ck(len(nodes)+1==len(tree.body),'guarded main omitted from source loading')
ns={'__name__':'independent_selection_source_only','__file__':str(A/'assemble.py')};exec(compile(ast.Module(body=nodes,type_ignores=[]),str(A/'assemble.py'),'exec'),ns)
S=ns['Selection'];ck(ns['CAPS']=={'files':8192,'leaf_bytes':256*2**20,'total_bytes':2*2**30,'metadata_read_bytes':16*2**20},'four original caps unchanged')
ck(set(config)=={'schema','successor_anchors','additional_fixed_metadata'}and set(config['successor_anchors'])==set(ns['SUCCESSOR_PATHS']),'closed configuration and10 fixed successor slots')
ck(sorted(k for k,v in config['successor_anchors'].items()if v['sha256']is None)==['materializer_peer','materializer_root'],'only final materializer reviews pending')
for k,v in config['successor_anchors'].items():assert v['path']==str(ns['SUCCESSOR_PATHS'][k])
checks.append('all10 successor paths fixed')
baseline=doc(ns['BASE'],ns['BASE_SHA']);history=doc(ns['HISTORY'],ns['HISTORY_SHA'])
ck(len(baseline)==17 and len(baseline['input_refs'])==4406,'exact17-field4406 baseline')
ck(history['jobs'][:5]==baseline['post_disposition_jobs']and [j['session_id']for j in history['jobs']]==[72360,87689,35992,None,46479,73700,64642]and len(history['all_known_control_pids'])==42,'issued seven jobs retain five originals and genuine null')
ck(history['root_disposition']==baseline['auditor_bundle']['root_disposition'],'original HOL auditor authority retained')
s=S()
for p,h in baseline['input_refs'].items():s.add(p,h,'independent baseline projection')
for p,h in ns['CURRENT'].items():s.add(p,h,'independent current sources')
for (p,h),retained in ns['HISTORICAL'].items():s.add(retained,h,'independent historical before')
ns['preserve_baseline'](s,baseline['input_refs']);checks.append('all4406 baseline entries conserved with exact two historical pairs')
ck(all(s.pins[ns['HISTORICAL'].get((p,h),p)]==h for p,h in baseline['input_refs'].items()),'independent full baseline digest map equality')
for p,h in ns['CURRENT'].items():ck(s.pins[p]==h,'physical current source kept '+Path(p).name)
for (p,h),before in ns['HISTORICAL'].items():
 ck(s.pins[before]==h,'exact retained before source kept '+Path(before).name)
 t=S();t.add(p,'a'*64,'unknown digest');ck(t.pins=={p:'a'*64},'unrecognized source digest not redirected '+Path(p).name)
bad=copy.deepcopy(s);p=next(p for p in baseline['input_refs']if p not in ns['CURRENT']);del bad.pins[p];reject('missing ordinary baseline pin',lambda:ns['preserve_baseline'](bad,baseline['input_refs']))
for n in ('post-disposition-history.json','root-one-shot-gate.json','preparation-result.json'):
 bad=copy.deepcopy(s);bad.pins[str(ns['OUTPUT']/n)]='a'*64;reject('future output '+n,lambda:ns['preserve_baseline'](bad,baseline['input_refs']))
f=str(R/'rocq/owned_only_fixture.v');a='a'*64;b='b'*64
reject('relative label',lambda:S().add('rocq/owned_only_fixture.v',a,'fixture'))
reject('noncanonical path label',lambda:S().add('/workspace//fixture',a,'fixture'))
reject('parent traversal label',lambda:S().add('/workspace/../fixture',a,'fixture'))
t=S();t.add(f,a,'fixture');reject('conflicting same-path digest',lambda:t.add(f,b,'fixture'))
t=S();t.pins={f'/fictional/{i}':a for i in range(8192)};reject('8193rd finite leaf',lambda:t.add(f,a,'fixture'))
reject('unselected Python canonical projection',lambda:S().add(ns['PY_ALIAS'],ns['PY_SHA'],'fixture'))
t=S();t.add(ns['PY_CANONICAL'],ns['PY_SHA'],'fixture');t.add(ns['PY_ALIAS'],ns['PY_SHA'],'fixture');ck(t.pins=={ns['PY_CANONICAL']:ns['PY_SHA']}and len(t.lexical_alias_declarations)==1,'single exact lexical alias does not add physical alias')
reject('wrong Python alias digest',lambda:t.add(ns['PY_ALIAS'],a,'fixture'))
inventory={'generation/owned':{'kind':'file','path':f,'sha256':a,'size':3}}
t=S();t.expand_doc(str(C/'fictional-inventory.json'),inventory);ck(t.pins=={}and len(t.opaque_inventories)==1,'inventory schema stays opaque even without special filename')
receipt='/workspace/.proof-native/owned_fixture/receipt.json';copy_path=str(C/'evidence/owned_fixture/receipt-copy.json');rd={'schema':1,'command':['fictional'],'inputs':{f:a},'evidence_files':{'request.json':b}}
t=S();t.expand_doc(copy_path,rd);ck(t.pins=={f:a},'copied receipt does not relocate evidence names')
t=S();t.explicit_native_receipts.add(receipt);t.expand_doc(receipt,rd);ck(t.pins=={f:a,str(Path(receipt).parent/'request.json'):b},'declared native original resolves relative evidence exactly')
reject('receipt evidence traversal',lambda:t.expand_doc(receipt,{'command':['fictional'],'inputs':{},'evidence_files':{'../private.json':a}}))
t=S();t.descriptors({'receipt_refs':[{'path':f,'sha256':a}]},'fixture');ck(t.pins=={f:a},'explicit descriptor array closes')
t=S();t.descriptors({'retained_metadata_copies':{f:{'path':copy_path,'sha256':a,'bytes':3}}},'fixture');ck(t.pins=={f:a,copy_path:a},'retained metadata copy joins original and copy digest')
t=S();t.descriptors({'path':f,'sha256':a,'imports':[]},'fixture');ck(not t.pins and len(t.extended_descriptors)==1,'extended descriptors recorded without automatic payload selection')
t=S();t.add(f,a,'fixture');t.add(str(C/'evidence/fictional/inventory-before.json'),b,'fixture');t.add(str(C/'evidence/fictional/test.stdout.json'),b,'fixture');t.add('/workspace/.proof-native/fictional/compiled/marker.json',b,'fixture')
def forbidden(*args):raise AssertionError('opaque fixture opened')
t.doc=forbidden;t.closure({});checks.append('opaque inventory/stdout/native marker leaves never opened')
recipe=doc(ns['RECIPE'],ns['RECIPE_SHA']);plan=doc(recipe['plan']['path'],recipe['plan']['sha256']);pins=doc(recipe['pins']['path'],recipe['pins']['sha256'])
ck(len(plan['modules'])==len(plan['order'])==len(pins)==694 and sum(len(v['imports'])for v in plan['modules'].values())==6675,'exact694 graph/6675 edges metadata')
ck(all(row['sha256']==pins[name]for name,row in plan['modules'].items()),'all694 graph/source pin declarations join')
materializer=config['successor_anchors']['materializer'];ms=read(materializer['path'],materializer['sha256']);mt=ast.parse(ms)
sm=ast.literal_eval(next(n.value for n in mt.body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='SOURCES'for t in n.targets)))
ck(all(list(sm[k])==[config['successor_anchors'][k]['path'],config['successor_anchors'][k]['sha256']]for k in ('plan','guard','outer','helper','source_root','source_peer','source_migration')),'current materializer source constants match seven configured V11 anchors')
build=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='build');bt=ast.get_source_segment(source.decode(),build)
ck(bt.index('s.closure(')<bt.index('closed_pins=dict(s.pins)')<bt.index('rows,total=s.census()')<bt.index("need(s.pins==closed_pins"),'complete closure before census and no post-census selected-pin mutation')
updates=[n for n in ast.walk(build)if isinstance(n,ast.Call)and isinstance(n.func,ast.Attribute)and isinstance(n.func.value,ast.Name)and n.func.value.id=='binding'and n.func.attr=='update']
ck(len(updates)==1 and {k.arg for k in updates[0].keywords}=={'recorded_utc','input_refs','post_disposition_jobs','all_known_control_pids'},'only four existing binding fields change')
ck("need(not finalize or not pending"in bt and "need(not finalize or not unresolved_extended"in bt,'pending final refs/extended omitted leaf block finalization')
ck("binding[k]==old[k]"in bt and "p.open('xb')"in bt,'other binding fields preserved and artifacts exclusive')
read(Path(__file__))
result={'schema':'persistent_string_promotion_selection_v7_independent_working_source_review_v1','reviewer':'history_union_peer','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'working_source_review_passed':True,'final_source_review_passed':False,'blocking_findings':[],'pending_final_anchors':['materializer_peer','materializer_root'],'checks':checks,'check_count':len(checks),'checked_files':checked,'assembler_source':{'path':str(A/'assemble.py'),'sha256':checked[str(A/'assemble.py')]},'draft_configuration':{'path':str(A/'source-anchors.pending.json'),'sha256':checked[str(A/'source-anchors.pending.json')]},'final_clearance_requirements':['Bind complete final configuration and concrete MAT root/peer sources, roles, source descriptor joins and empty blocking findings.','Review exact final selection/map census/source-freeze; this working-source record grants no final binding acceptance.'],'selected_payload_contents_read':False,'actual_build_called':False,'physical_leaf_census_performed':False,'actual_prepare_executed':False,'final_binding_accepted':False,'proof_acceptance':False,'full_port_complete':False}
p=H/'working-source-review.json';b=(json.dumps(result,indent=2,sort_keys=True,allow_nan=False)+'\n').encode();p.open('xb').write(b)
print(json.dumps({'review':str(p),'sha256':hashlib.sha256(b).hexdigest(),'checks':len(checks),'final_source_review_passed':False,'full_port_complete':False},sort_keys=True))
