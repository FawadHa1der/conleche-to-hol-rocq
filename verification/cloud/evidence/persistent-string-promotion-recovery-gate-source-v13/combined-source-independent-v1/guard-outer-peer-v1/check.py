#!/usr/bin/env python3
"""Finite source/descriptor review; never executes either entry point or preflight."""
import ast
import copy
import hashlib
import json
from pathlib import Path

R = Path('/workspace/conleche-to-hol-rocq')
C = R/'verification/cloud'
E = C/'evidence'
H = E/'persistent-string-promotion-recovery-gate-source-v13'
HERE = Path(__file__).parent
PINS = {
    E/'run-persistent-string-promotion-guard-v12.py': '0e19b3665e8c2aa3e6b050321dd0fd6f215cda582794e309c407abacd92ab3a5',
    E/'launch-persistent-string-promotion-actual-v12.py': '1aee4d3e8ea081d71394db80b5a08da43dd9acf8cb6655990eedb6ee4c70d76d',
    E/'persistent-string-promotion-recovery-gate-source-v12/source_migration.py': '520c1f0bd857c175ce05ad1edb3e0018a0fdda50c9745643e4525d815a9fa9b0',
    E/'persistent-string-promotion-recovery-gate-source-v12/guard-command-template.json': 'c2f3f443a146087d39b34ee2dcc17a02c48c9fc30921effd36815870c885ed42',
    C/'persistent-string-promotion-launcher-candidate-v12.json': '23e6b1b3ca3450ba76c289eac30a9ed2038f59e538bc118dc6ad471b03514d76',
    E/'run-persistent-string-promotion-guard-v13.py': '582b357bbee221320917326624de9dd4eefdd2319884935e653c819343e589f1',
    E/'launch-persistent-string-promotion-actual-v13.py': 'ae8e2d2d2c0b3c24b97c331fddda7179f664b712fc6a6111a2d39663a5d0f330',
    C/'persistent-string-promotion-launcher-candidate-v13.json': '0b5b53e90042105894db501fe680c4f648dcb22995915644aafa3b655182e498',
    H/'guard-command-template.json': '21de5d2c2ec5d6204072cdc5fc67907f27ad7f4fca5f44b309d1e08297e69b11',
    H/'source_migration.py': 'b62997ab33ec7ed605cad3a560cb333ec1b6e4e6e6c0c6688e4acdcbfd46f3ed',
    H/'recovery_operational_v13.py': 'e9c7341963134cadde79b32db7d5b793f3361e2fae1c294004fe6cdbad8db588',
    H/'helper-representation-integration-v1/recovery_operational_v13.represented.py': 'e9c7341963134cadde79b32db7d5b793f3361e2fae1c294004fe6cdbad8db588',
}
checks = []
def check(name, condition):
    if not condition:
        raise AssertionError(name)
    checks.append(name)

contents = {}
for path, digest in PINS.items():
    raw = path.read_bytes()
    check('exact pinned bytes: '+str(path.relative_to(R)), hashlib.sha256(raw).hexdigest() == digest)
    contents[path] = raw.decode('utf-8')

def src(path):
    return contents[path]
def doc(path):
    return json.loads(src(path))
def statements(text):
    result = {}
    for n in ast.parse(text).body:
        if isinstance(n, (ast.FunctionDef, ast.ClassDef)):
            key = 'def '+n.name
        elif isinstance(n, ast.Assign):
            key = 'assign '+','.join(ast.unparse(t) for t in n.targets)
        else:
            key = 'other '+ast.dump(n, include_attributes=False)
        check('unique top-level statement '+key[:100], key not in result)
        result[key] = (n, ast.get_source_segment(text, n))
    return result

old_migration = src(E/'persistent-string-promotion-recovery-gate-source-v12/source_migration.py')
migration = src(H/'source_migration.py')
check('V13 migration conserves entire V12 byte prefix', migration.startswith(old_migration))
old_ms = statements(old_migration)
new_ms = statements(migration)
migration_added = set(new_ms)-set(old_ms)
check('V13 migration only adds statements', set(old_ms) <= set(new_ms))
for key in old_ms:
    check('migration prior statement bytes '+key[:90], old_ms[key][1] == new_ms[key][1])

routes = {}
changed = {
    'run-persistent-string-promotion-guard': {'def v7_source_authority','def main_v7','assign V7_PLAN','assign V7_PLAN_SHA','assign V7_OUTER','assign V7_OUTER_SHA','assign V7_REVIEW','assign V7_MODULES'},
    'launch-persistent-string-promotion-actual': {'def preflight_v7','def main_v7','assign V7_PLAN','assign V7_PLAN_SHA'},
}
for stem, allowed in changed.items():
    before = src(E/(stem+'-v12.py'))
    after = src(E/(stem+'-v13.py'))
    old, new = statements(before), statements(after)
    check(stem+' exact migration embedded once before and after', before.count(old_migration)==1 and after.count(migration)==1)
    check(stem+' no prior top-level statement removed', set(old)<=set(new))
    actual = {k for k in old if old[k][1] != new[k][1]}
    check(stem+' exact closed changed statement set', actual == allowed)
    additions = migration_added | ({'assign V13_BUILD','assign V13_LOG','assign V13_OUT','def v13_save'} if stem.startswith('launch') else set())
    check(stem+' exact closed added statement set', set(new)-set(old) == additions)
    for key in set(old)-allowed:
        check(stem+' conserved statement '+key[:80], old[key][1] == new[key][1])
    routes[stem] = (old, new)

g0,g1 = routes['run-persistent-string-promotion-guard']
o0,o1 = routes['launch-persistent-string-promotion-actual']
check('guard authority only root-review schema version changed', g0['def v7_source_authority'][1].replace('_review_v12','_review_v13') == g1['def v7_source_authority'][1])
expected = g0['def main_v7'][1].replace('_plan_v12','_plan_v13').replace(
    "    historical_new_pool=V12PoolHistoricalSourceView(probe,'bound',new_pool_provenance)",
    "    preparation_provenance=v13_preparation_provenance(probe,history)\n    historical_preparation=V13PreparationHistoricalSourceView(probe,'bound',preparation_provenance)\n    historical_new_pool=V12PoolHistoricalSourceView(historical_preparation,'bound',new_pool_provenance)")
check('guard main exact Preparation reader insertion and plan schema only', expected == g1['def main_v7'][1])
expected = o0['def preflight_v7'][1].replace('_plan_v12','_plan_v13').replace('V12_','V13_').replace(
    '    plan,recipe=v12_verify_current_recipe(snapshot,v7plan,plan,loop_provenance,pool_provenance,new_pool_provenance)',
    '    preparation_provenance=v13_preparation_provenance(snapshot,history)\n    plan,recipe=v13_verify_current_recipe(snapshot,v7plan,plan,loop_provenance,pool_provenance,new_pool_provenance,preparation_provenance)')
check('outer preflight exact migration call/schema/destination changes only', expected == o1['def preflight_v7'][1])
check('outer main exact destination/save rename only', o0['def main_v7'][1].replace('V12_','V13_').replace('v12_save','v13_save') == o1['def main_v7'][1])
check('outer v13_save is exact destination-renamed v12_save', o0['def v12_save'][1].replace('V12_','V13_').replace('v12_save','v13_save') == o1['def v13_save'][1])

p0 = doc(C/'persistent-string-promotion-launcher-candidate-v12.json')
p1 = doc(C/'persistent-string-promotion-launcher-candidate-v13.json')
for key in ('resource_contract','base_guard','base_outer','base_plan','source_modules','import_edges','expected_reuse','expected_fresh','initial_disposition_later_jobs_must_be_empty','ordinary_route_delegates_exact_V6_guard_main','original_V6_globals_and_definitions_preserved'):
    check('plan conserved '+key, p0[key] == p1[key])
for key in ('ready','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'):
    check('plan inert '+key, p1[key] is False)
check('plan runtime anchors remain exact null-key map', p1['actual_anchors'] == p0['actual_anchors'] and all(v is None for v in p1['actual_anchors'].values()))
check('four checked modules unchanged in cardinality and names', set(p1['modules']) == set(p0['modules']) == {'recovery','post','peer','capture'})
for key in ('post','peer','capture'):
    check('checked non-recovery module conserved '+key, p1['modules'][key] == p0['modules'][key])
check('selected helper exact', p1['modules']['recovery'] == {'path':str(H/'recovery_operational_v13.py'),'sha256':PINS[H/'recovery_operational_v13.py']})
check('guard exact four-module descriptor', ast.literal_eval(g1['assign V7_MODULES'][0].value) == p1['modules'])
for label, st in (('guard',g1),('outer',o1)):
    check(label+' plan digest exact', ast.literal_eval(st['assign V7_PLAN_SHA'][0].value) == PINS[C/'persistent-string-promotion-launcher-candidate-v13.json'])
    check(label+' plan path exact', ast.unparse(st['assign V7_PLAN'][0].value) == "CLOUD / 'persistent-string-promotion-launcher-candidate-v13.json'")
check('guard outer descriptor digest exact', ast.literal_eval(g1['assign V7_OUTER_SHA'][0].value) == PINS[E/'launch-persistent-string-promotion-actual-v13.py'])
check('producer argv only plan/pins/build V7-to-V8 path changes', len(p1['command_argv']) == len(p0['command_argv']) == 26 and [i for i,(a,b) in enumerate(zip(p0['command_argv'],p1['command_argv'])) if a!=b] == [7,9,15] and all(p1['command_argv'][i] == p0['command_argv'][i].replace('-v7','-v8') for i in (7,9,15)))
check('fresh destination transition exact', p1['destinations'] == {k:v.replace('-v7','-v8') for k,v in p0['destinations'].items()})

t0 = doc(E/'persistent-string-promotion-recovery-gate-source-v12/guard-command-template.json')
t1 = doc(H/'guard-command-template.json')
check('template keys conserved', set(t0) == set(t1))
check('template closed delta', {k for k in t0 if t0[k]!=t1[k]} == {'schema','guard','outer','argv'})
check('template schema exact', t1['schema'] == 'persistent_string_promotion_v13_guard_dispatch_template_v1')
check('template guard exact', t1['guard'] == {'path':str(E/'run-persistent-string-promotion-guard-v13.py'),'sha256':PINS[E/'run-persistent-string-promotion-guard-v13.py']})
check('template outer exact', t1['outer'] == {'path':str(E/'launch-persistent-string-promotion-actual-v13.py'),'sha256':PINS[E/'launch-persistent-string-promotion-actual-v13.py']})
check('nine argv and unchanged isolated loader', len(t1['argv']) == len(t0['argv']) == 9 and t1['argv'][:5] == t0['argv'][:5] and t1['argv'][1:4] == ['-I','-B','-c'])
check('dispatch exact guard arguments', t1['argv'][5:7] == [t1['guard']['path'],t1['guard']['sha256']])
check('fresh boundary path and absent gate digest', t1['argv'][7:] == [str(E/'persistent-string-promotion-boundary-bindings-v10/root-one-shot-gate.json'),None])
check('template actual values absent', t1['actual_gate'] is None and t1['actual_command_request'] is None)
for key in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'):
    check('template inert '+key, t1[key] is False)

# Execute only the isolated, unchanged, pure checked-frame predicate on owned tiny data.
# No guard/outer module execution, imports, main, preflight, filesystem/process helpers.
def require(condition, message):
    if not condition:
        raise ValueError(message)
namespace = {'require':require}
frame_node = o1['def v7_checked_frame'][0]
exec(compile(ast.Module(body=[frame_node],type_ignores=[]), '<isolated-pure-checked-frame>', 'exec'),namespace)
valid = {'gate_path':'owned-fictional-gate','gate_sha256':'a'*64,'modules':{k:{} for k in ('recovery','post','peer','capture')},'bound':object(),'source_refs':{}}
namespace['_V7_CHECKED_FRAME'] = valid
check('pure checked frame accepts exact owned shape', namespace['v7_checked_frame']('owned-fictional-gate','a'*64) is valid)
fixtures = [
    ('absent frame',None,'owned-fictional-gate','a'*64),
    ('wrong path',valid,'other-fictional-gate','a'*64),
    ('wrong digest',valid,'owned-fictional-gate','b'*64),
    ('extra frame key',dict(valid,unexpected=True),'owned-fictional-gate','a'*64),
    ('missing module',dict(valid,modules={k:{} for k in ('recovery','post','peer')}),'owned-fictional-gate','a'*64),
    ('extra module',dict(valid,modules=dict(valid['modules'],provider={})),'owned-fictional-gate','a'*64),
]
for label,frame,path,digest in fixtures:
    namespace['_V7_CHECKED_FRAME'] = frame
    try:
        namespace['v7_checked_frame'](path,digest)
    except ValueError:
        rejected = True
    else:
        rejected = False
    check('pure checked frame rejects '+label,rejected)

report = {
    'schema':'persistent_string_promotion_v13_guard_outer_independent_source_component_v1',
    'source_component_review_passed':True,
    'blocking_findings':[],
    'checked_files':{str(p):h for p,h in PINS.items()},
    'check_script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    'check_count':len(checks),
    'checks':checks,
    'scope':'Finite pinned guard/outer/migration/helper bytes and plan/template descriptors. Exact V12 conservation plus closed V13 route deltas; seven tiny isolated unchanged checked-frame interface cases. No entry point, preflight, process scan, preparation, worker, compiler, proof, runtime payload map, actual authority, or final combined source review was executed or asserted. Provider/helper internals, MAT8 and final runtime closure are separate reviews.',
    'execution_authorization':False,
    'compiler_launch_authorized':False,
    'proof_acceptance':False,
    'full_port_complete':False,
}
with (HERE/'review.json').open('x') as f:
    json.dump(report,f,indent=2,sort_keys=True,allow_nan=False)
    f.write('\n')
print(json.dumps({'check_count':len(checks),'review_sha256':hashlib.sha256((HERE/'review.json').read_bytes()).hexdigest(),'source_component_review_passed':True,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
