"""Source descriptor wiring only; never dereferences operational metadata."""
import ast, hashlib, json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-recovery-gate-source-v10'
P=E/'persistent-string-promotion-recovery-independent-source-v10'
paths={'plan':C/'persistent-string-promotion-launcher-candidate-v10.json',
       'outer':E/'launch-persistent-string-promotion-actual-v10.py',
       'guard':E/'run-persistent-string-promotion-guard-v10.py',
       'materializer':E/'persistent-string-promotion-boundary-builder-source-v5/materialize_boundary.draft.py',
       'helper':H/'recovery_operational_v10.py','migration':H/'source_migration.py'}
raw={k:p.read_bytes()for k,p in paths.items()};sha={k:hashlib.sha256(v).hexdigest()for k,v in raw.items()}
checked={str(paths[k]):v for k,v in sha.items()};plan=json.loads(raw['plan']);cases=[]
def check(name,value):assert value,name;cases.append(name)
def node(key,name):return next(n.value for n in ast.parse(raw[key]).body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id==name for t in n.targets))
def literal(key,name):return ast.literal_eval(node(key,name))
modules=literal('guard','V7_MODULES');sources=literal('materializer','SOURCES')
check('physical module map equals plan',modules==plan['modules'])
check('new helper selected by physical and pure callers',modules['recovery']=={'path':str(paths['helper']),'sha256':sha['helper']}and sources['helper']==(str(paths['helper']),sha['helper']))
for key in ('outer','guard'):
 check(key+' exact plan digest',literal(key,'V7_PLAN_SHA')==sha['plan'])
 check(key+' exact plan path',ast.dump(node(key,'V7_PLAN'),include_attributes=False)==ast.dump(ast.parse("CLOUD/'persistent-string-promotion-launcher-candidate-v10.json'",mode='eval').body,include_attributes=False))
check('guard exact outer digest',literal('guard','V7_OUTER_SHA')==sha['outer'])
for key in ('plan','guard','outer'):
 check('pure source ref '+key,sources[key]==(str(paths[key]),sha[key]))
check('pure migration source ref',sources['source_migration']==(str(paths['migration']),sha['migration']))
check('draft source clearances deliberately null',sources['source_root']==(str(C/'persistent-string-promotion-recovery-root-source-review-v10.json'),None)and sources['source_peer']==(str(C/'persistent-string-promotion-recovery-independent-source-review-v10.json'),None))
check('exclusive V5 boundary generation',ast.dump(node('materializer','OUTPUT'),include_attributes=False)==ast.dump(ast.parse("E+'/persistent-string-promotion-boundary-bindings-v5'",mode='eval').body,include_attributes=False))
check('plan actual anchors inert',plan['ready']is False and all(v is None for v in plan['actual_anchors'].values()))
check('plan migration descriptor',plan['historical_source_migration']['source']=={'path':str(paths['migration']),'sha256':sha['migration']})
check('plan binds selected helper and migration bytes',plan['source_inputs'][str(paths['helper'])]==sha['helper']and plan['source_inputs'][str(paths['migration'])]==sha['migration'])
check('source plan cannot authorize proof',all(plan[k]is False for k in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete')))
result={'schema':'v10_independent_source_descriptor_wiring_v1','checked_files':checked,'cases':cases,'passed':len(cases),'actual_payloads_read':False,'proof_acceptance':False,'full_port_complete':False}
with (P/'final-binding-results.json').open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'passed':len(cases),'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
