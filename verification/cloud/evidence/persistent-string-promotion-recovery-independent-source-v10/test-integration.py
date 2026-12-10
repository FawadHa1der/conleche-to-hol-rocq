"""Independent AST/routing checks of named source buffers only.

Does not import an operational module or call prepare, materialize, a gate,
an archive reader, compiler, process scanner or resource checker.
"""
import ast
import hashlib
import json
from pathlib import Path

ROOT = Path('/workspace/conleche-to-hol-rocq')
E = ROOT / 'verification/cloud/evidence'
HERE = E / 'persistent-string-promotion-recovery-independent-source-v10'
PATHS = {
    'old_outer': E / 'launch-persistent-string-promotion-actual-v9.py',
    'outer': E / 'launch-persistent-string-promotion-actual-v10.py',
    'old_guard': E / 'run-persistent-string-promotion-guard-v9.py',
    'guard': E / 'run-persistent-string-promotion-guard-v10.py',
    'old_materializer': E / 'persistent-string-promotion-boundary-builder-source-v4/materialize_boundary.py',
    'materializer': E / 'persistent-string-promotion-boundary-builder-source-v5/materialize_boundary.draft.py',
    'migration': E / 'persistent-string-promotion-recovery-gate-source-v10/source_migration.py',
}
raw = {key: path.read_bytes() for key, path in PATHS.items()}
trees = {key: ast.parse(value) for key, value in raw.items()}
checked = {str(PATHS[key]): hashlib.sha256(value).hexdigest() for key, value in raw.items()}
cases = []

def check(name, condition):
    assert condition, name
    cases.append(name)

def nodes(tree):
    return {n.name: n for n in tree.body if isinstance(n, (ast.FunctionDef, ast.ClassDef))}

def shape(node):
    return ast.dump(node, include_attributes=False)

def text(key, name):
    return ast.get_source_segment(raw[key].decode(), nodes(trees[key])[name])

for kind, changed in (
    ('outer', {'preflight_v7', 'main_v7'}),
    ('guard', {'v7_source_authority', 'main_v7'}),
    ('materializer', {'retained_pure_functions', 'source_closure', 'prepare'}),
):
    old, new = nodes(trees['old_' + kind]), nodes(trees[kind])
    check(kind + ' retains every historical definition', set(old) <= set(new))
    actual = {name for name in old if shape(old[name]) != shape(new[name])}
    check(kind + ' exact changed definition set', actual == changed)
    for name in sorted(set(old) - changed):
        check(kind + ' conserved ' + name, shape(old[name]) == shape(new[name]))

migration = [n for n in trees['migration'].body if isinstance(n, (ast.Assign, ast.FunctionDef, ast.ClassDef))]
names = {n.name for n in migration if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
constants = {n.targets[0].id for n in migration if isinstance(n, ast.Assign)}
for kind in ('outer', 'guard'):
    selected = [n for n in trees[kind].body if
                isinstance(n, (ast.FunctionDef, ast.ClassDef)) and n.name in names or
                isinstance(n, ast.Assign) and len(n.targets) == 1 and
                isinstance(n.targets[0], ast.Name) and n.targets[0].id in constants]
    check(kind + ' exact embedded migration AST', list(map(shape, selected)) == list(map(shape, migration)))

def ordered(label, source, terms):
    positions = [source.index(term) for term in terms]
    check(label, positions == sorted(positions) and len(set(positions)) == len(positions))

ordered('outer current verification precedes full predecessor/closure/validation', text('outer', 'preflight_v7'),
        ['provenance=v10_provenance(', 'plan,recipe=v10_verify_current_recipe(', 'previous=predecessors(',
         'v9_validate_observed_input_closure(', "frame['modules']['recovery']['validate'](",
         "frame['bound'].finish()", 'bindings=snapshot.finish()', 'scan=scan_groups('])
ordered('guard provenance and old source closure before physical finish and imports', text('guard', 'main_v7'),
        ['probe.map(plan[', 'provenance=v10_provenance(', 'v7_bind_base_source_closure(V10HistoricalSourceView(',
         'probe.finish()', 'for name,content in helpers.items():'])
ordered('pure explicit observation and provenance before old closure', text('materializer', 'prepare'),
        ['snapshot.file(PYTHON,PYTHON_SHA)', 'checked=modules(memory)', "provenance=legacy['v10_provenance'](",
         'root=source_closure(', 'for path,(pinned_sha,_) in tuple(memory.inputs.items()):snapshot.file(path,pinned_sha)',
         "base,_=legacy['v10_verify_current_recipe'](", "previous=legacy['predecessors'](",
         "legacy['v9_validate_observed_input_closure'](", "inputs=h['Inputs'](",
         "context=h['bundle_checks'](", "leaders,pids,last,sessions=h['later_history'](",
         'memory._prepared_snapshot=snapshot', 'prepared_snapshot(memory)'])
ordered('old recipe view finishes before direct current source reads', text('migration', 'v10_verify_current_recipe'),
        ["old=verify_recipe(V10HistoricalSourceView(snapshot,'snapshot',provenance),historical)",
         "recipe=v10_doc(snapshot,recovery['current_recipe'])", "for name,row in new_plan['modules'].items():",
         "snapshot.file(ROOT/row['path'],row['sha256'])"])

check('ordinary guard route still delegates unchanged main',
      "if gate.get('schema')=='persistent_string_promotion_root_one_shot_schedule_v2':" in text('guard', 'main_v7') and
      'return main()' in text('guard', 'main_v7'))
check('source view never writes backend observed maps',
      not any(isinstance(n, ast.Attribute) and isinstance(n.ctx, ast.Store) and n.attr in ('files', 'pins', 'inputs', 'observations')
              for n in ast.walk(nodes(trees['migration'])['V10HistoricalSourceView'])))
check('prepared observation copy remains distinct construction',
      'memory._prepared_snapshot_observations=dict(snapshot.files)' in text('materializer', 'prepare'))
check('unchanged seven-tuple prepare return',
      'return result,memory,checked,legacy,plan,base,previous' in text('materializer', 'prepare'))
check('materialize retrieves prepared view',
      'snapshot=prepared_snapshot(memory)' in text('materializer', 'materialize'))
for name in ('BINDING_KEYS', 'FALSE', 'PYTHON', 'PYTHON_SHA'):
    def assignment(tree):
        return next(n for n in tree.body if isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id == name for t in n.targets))
    check('unchanged protocol/domain ' + name, shape(assignment(trees['old_materializer'])) == shape(assignment(trees['materializer'])))

result = {'schema': 'persistent_string_promotion_v10_independent_source_integration_v1',
          'checked_files': checked, 'passed': len(cases), 'cases': cases,
          'scope': 'Static source conservation and routing only; no actual preparation, physical identity, absence, archive or proof verification.',
          'actual_prepare_or_materialize_called': False, 'execution_authorization': False,
          'proof_acceptance': False, 'full_port_complete': False}
with (HERE / 'integration-results.json').open('x') as stream:
    json.dump(result, stream, indent=2, sort_keys=True); stream.write('\n')
print(json.dumps({'passed': len(cases), 'checked_source_count': len(checked), 'proof_acceptance': False, 'full_port_complete': False}, sort_keys=True))
