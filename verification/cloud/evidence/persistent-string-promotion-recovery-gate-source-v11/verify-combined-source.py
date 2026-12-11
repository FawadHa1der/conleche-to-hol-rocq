"""Combined source checks only. Does not import guard/outer or call materializer prepare."""
import ast,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-recovery-gate-source-v11';M=E/'persistent-string-promotion-boundary-builder-source-v6'
checked={};checks=[]
def raw(p,h=None):
 p=Path(p);assert p.is_relative_to(C);b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or h==d,(p,d,h);checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(raw(p,h))
def check(name,value):
 if not value:raise AssertionError(name)
 checks.append(name)
def defs(s):
 nodes=[n for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))];assert len(nodes)==len({n.name for n in nodes});return {n.name:ast.dump(n,include_attributes=False)for n in nodes}
def literals(s,names,ns=None):
 ns={}if ns is None else dict(ns)
 nodes=[n for n in ast.parse(s).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in names]
 assert {n.targets[0].id for n in nodes}==set(names)
 exec(compile(ast.Module(body=nodes,type_ignores=[]),'<selected source literals>','exec'),ns);return ns
source=raw(H/'source_migration.py','acd8f18fc7a561196bc0b4eec6b6198732d0200230f62afc998695c94ff7417f')
helper=raw(H/'recovery_operational_v11.py','df8bb6ce5aeab71a49c9ce675f7655a7e1bf6d791cb016cecddc7298585d56b1')
oldsource=raw(E/'persistent-string-promotion-recovery-gate-source-v10/source_migration.py','54e6e9cfcd1ad403185e9bf238d5f5e919f1e5712b513945e311672dce9aecd5')
check('complete frozen V10 migration prefix preserved',source.startswith(oldsource))
check('all original V10 migration definitions conserved',all(defs(source)[k]==v for k,v in defs(oldsource).items()))
plan=doc(C/'persistent-string-promotion-launcher-candidate-v11.json');recipe=doc(C/'persistent-string-promotion-launch-candidate-v6.json','6cb5364ce529e1e9ecb998cbc873891d7785840c0b01355c05faa38cf6d21ca1')
check('inert V11 plan and fixed V6 recipe',plan['schema']=='persistent_string_promotion_recovery_source_plan_v11'and plan['recipe']==plan['current_recipe']=={'path':str(C/'persistent-string-promotion-launch-candidate-v6.json'),'sha256':'6cb5364ce529e1e9ecb998cbc873891d7785840c0b01355c05faa38cf6d21ca1'})
check('source plan has no runtime authority',all(plan[k]is False for k in ('ready','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete')))
check('source plan actual anchors remain18null',len(plan['actual_anchors'])==18 and all(v is None for v in plan['actual_anchors'].values()))
check('producer command and full policy unchanged',plan['command_argv']==recipe['command_argv']and plan['resource_contract']==recipe['resource_contract'])
check('new runtime destinations derive only from V6 recipe',plan['destinations']=={k:recipe['destinations'][k]for k in ('build','log','outer_evidence')})
check('exact new helper module source',plan['modules']['recovery']=={'path':str(H/'recovery_operational_v11.py'),'sha256':checked[str(H/'recovery_operational_v11.py')]})
deps=doc(recipe['plan']['path'],recipe['plan']['sha256']);pins=doc(recipe['pins']['path'],recipe['pins']['sha256'])
check('all694 current physical source labels use V6metadata',len(deps['modules'])==len(pins)==694 and all(plan['source_inputs'].get(str(R/row['path']))==row['sha256']==pins[name]for name,row in deps['modules'].items()))
check('both exact retained old sources separately pinned',plan['source_inputs'].get(str(E/'pool-copy0-body-reduction-repair-source-v1/before/AguaLArenaPoolCopy0.v'))=='31b28fa5d3ce18ed663188c376c601727b74afc568075b0997d8c0092a0dc280'and plan['source_inputs'].get(str(E/'pool-copy0-loop-conversion-repair-source-v1/before/AguaLArenaPoolCopy0Loop.v'))=='5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f')
fragment=ast.parse(source).body;fragment=[n for n in fragment if isinstance(n,(ast.Assign,ast.FunctionDef,ast.ClassDef))]
names={n.name for n in fragment if isinstance(n,(ast.FunctionDef,ast.ClassDef))};constants={n.targets[0].id for n in fragment if isinstance(n,ast.Assign)}
conservation={}
for kind,filename,oldhash,allowed in [('guard','run-persistent-string-promotion-guard','a90388f86cb6221976e3562a3162756edccfa8e508809e96f88ce7cfb933154a',{'v7_source_authority','main_v7'}),('outer','launch-persistent-string-promotion-actual','790d5c14700c0746ba3578c870171632a3f58c6612402ce49c21e694aafda2e7',{'preflight_v7','main_v7'})]:
 old=raw(E/(filename+'-v10.py'),oldhash);new=raw(E/(filename+'-v11.py'))
 before,after=defs(old),defs(new);changed={k for k in before if before[k]!=after.get(k)}
 check(kind+' only expected existing call sites change',changed==allowed and set(before)<=set(after))
 selected=[n for n in ast.parse(new).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))and n.name in names or isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in constants]
 check(kind+' exact complete embedded migration AST',[ast.dump(n,include_attributes=False)for n in selected]==[ast.dump(n,include_attributes=False)for n in fragment])
 conservation[kind]={'changed':sorted(changed),'unchanged':sorted(set(before)-changed),'added':sorted(set(after)-set(before))}
 values=literals(new,{'V7_PLAN','V7_PLAN_SHA'},{'CLOUD':C})
 check(kind+' exact plan binding',str(values['V7_PLAN'])==str(C/'persistent-string-promotion-launcher-candidate-v11.json')and values['V7_PLAN_SHA']==checked[str(C/'persistent-string-promotion-launcher-candidate-v11.json')])
 if kind=='guard':
  values=literals(new,{'V7_MODULES','V7_OUTER','V7_OUTER_SHA','V7_REVIEW'},{'CLOUD':C})
  check('guard helper modules equal plan',values['V7_MODULES']==plan['modules'])
  check('guard exact outer binding',str(values['V7_OUTER'])==str(E/'launch-persistent-string-promotion-actual-v11.py')and values['V7_OUTER_SHA']==hashlib.sha256((E/'launch-persistent-string-promotion-actual-v11.py').read_bytes()).hexdigest())
  check('guard fixed rootreview path',str(values['V7_REVIEW'])==str(C/'persistent-string-promotion-recovery-root-source-review-v11.json'))
 else:
  values=literals(new,{'V11_BUILD','V11_LOG','V11_OUT'},{'Path':Path})
  check('outer exact V6 paths',all(str(values['V11_'+key])==recipe['destinations'][target]for key,target in [('BUILD','build'),('LOG','log'),('OUT','outer_evidence')]))
oldmat=raw(E/'persistent-string-promotion-boundary-builder-source-v5/materialize_boundary.py','43efb916bc0ecc66a704a8bf9ad2314df7a9eb0a8577308126f287f6c0e87037');mat=raw(M/'materialize_boundary.draft.py')
before,after=defs(oldmat),defs(mat);changed={k for k in before if before[k]!=after.get(k)}
check('materializer only three existing source/provenance interfaces change',changed=={'retained_pure_functions','source_closure','prepare'}and set(before)==set(after))
conservation['materializer']={'changed':sorted(changed),'unchanged':sorted(set(before)-changed),'added':[]}
values=literals(mat,{'ROOT','CLOUD','E','SOURCES','OUTPUT'});sources=values['SOURCES']
check('materializer output is fresh V6 path',values['OUTPUT']==str(E/'persistent-string-promotion-boundary-bindings-v6'))
for key,p in [('plan',C/'persistent-string-promotion-launcher-candidate-v11.json'),('guard',E/'run-persistent-string-promotion-guard-v11.py'),('outer',E/'launch-persistent-string-promotion-actual-v11.py'),('helper',H/'recovery_operational_v11.py'),('source_migration',H/'source_migration.py')]:
 check('materializer exact source '+key,list(sources[key])==[str(p),checked[str(p)]])
check('materializer exactly two unresolved review digests',{k for k,v in sources.items()if v[1]is None}=={'source_root','source_peer'})
check('materializer future review paths exact',sources['source_root'][0]==str(C/'persistent-string-promotion-recovery-root-source-review-v11.json')and sources['source_peer'][0]==str(C/'persistent-string-promotion-recovery-independent-source-review-v11.json'))
result={'schema':'promotion_v11_combined_inert_source_checks_v1','checks':checks,'check_count':len(checks),'conservation':conservation,'checked_source_and_metadata':checked,
 'scope':'AST and declared source/plan metadata checks only. No guard/outer/module execution, materializer preparation, canonical/native/archive payload reads, process scans or gates.',
 'materializer_review_pins_pending':True,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
p=H/'combined-source-checks.json'
with p.open('x')as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'checks':len(checks),'result_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'full_port_complete':False},sort_keys=True))
