"""Independent finite metadata and memory-only fixture review; writes results only."""
from pathlib import Path
import ast
import builtins
import copy
import hashlib
import json
import sys

R = Path('/workspace/conleche-to-hol-rocq')
E = R / 'verification/cloud/evidence'
D = E / 'persistent-string-promotion-v13-d12-selection-builder-source-v1'
O = D / 'independent-v1'
candidate = D / sys.argv[1]
wanted_sha = sys.argv[2]
output = O / sys.argv[3]
assert output.parent == O and candidate.parent == D
source = candidate.read_bytes()
assert hashlib.sha256(source).hexdigest() == wanted_sha
tree = ast.parse(source)
checks, negatives, unexpected = [], [], []
def need(value, label):
    assert value, label
    checks.append(label)
def literal(name):
    nodes = [n.value for n in tree.body if isinstance(n, ast.Assign)
             and any(isinstance(t, ast.Name) and t.id == name for t in n.targets)]
    assert len(nodes) == 1
    return ast.literal_eval(nodes[0])
fixed, active = literal('FIXED'), literal('ACTIVE')
buffers, checked = {}, {}
def read(ref):
    p, h = ref['path'], ref['sha256']
    assert p.startswith(str(R / 'verification/cloud') + '/') and Path(p).suffix in {'.py', '.json'}
    if p not in buffers:
        b = Path(p).read_bytes()
        assert hashlib.sha256(b).hexdigest() == h
        buffers[p] = b
        checked[p] = {'sha256': h, 'bytes': len(b)}
    assert checked[p]['sha256'] == h
    return json.loads(buffers[p]) if p.endswith('.json') else None
for ref in list(fixed.values()) + list(active.values()):
    read(ref)
old = json.loads(buffers[fixed['old_resolved']['path']])
old_template = json.loads(buffers[fixed['old_template']['path']])
old_sc = json.loads(buffers[fixed['old_declaration']['path']])['input_refs']
for key in ['base_projection', 'policy']:
    read(old['known_source_anchors'][key])
for row in old['explicit_source_map_closures']:
    read(row['descriptor'])
for key in ['downstream_component_peer', 'downstream_component_root',
            'selection_assembler_source_peer', 'selection_assembler_source_root']:
    read(old['pending_pre_selection_descriptors'][key])
pending_raw = (D / 'parameters.pending-v2.json').read_bytes()
assert hashlib.sha256(pending_raw).hexdigest() == 'b51bebfe7e79a9ba6cf1b4162b5a90c9549febfaf3ac814a49ac33882342e663'
pending = json.loads(pending_raw)
choice = read(pending['root_path_choice'])
imports = {n.name for item in tree.body if isinstance(item, ast.Import) for n in item.names}
imports |= {item.module for item in tree.body if isinstance(item, ast.ImportFrom)}
need(imports <= {'ast', 'copy', 'hashlib', 'json', 'math', 're', 'pathlib'}, 'finite pure stdlib imports only')
modules = {name: __import__(name) for name in imports}
def only_import(name, globals=None, locals=None, fromlist=(), level=0):
    assert level == 0 and name in modules, ('forbidden import', name)
    return modules[name]
def denied(*args, **kwargs):
    raise AssertionError('forbidden builder capability')
safe = dict(vars(builtins))
safe.update(__import__=only_import, open=denied, eval=denied, exec=denied, compile=denied)
ns = {'__name__': '_independent_memory_fixture_builder', '__builtins__': safe}
exec(compile(source, '<reviewed-pure-builder>', 'exec'), ns)
enc = lambda value: (json.dumps(value, sort_keys=True, ensure_ascii=True,
                               separators=(',', ':'), allow_nan=False) + '\n').encode()
def put(target, path, value):
    b = enc(value)
    target[path] = b
    return {'path': path, 'sha256': hashlib.sha256(b).hexdigest()}
def rec(mapping, root=False):
    v = {'schema': 'FICTIONAL_IN_MEMORY_REVIEW', 'source_review_passed': True,
         'blocking_findings': [], 'checked_files': mapping,
         'execution_authorization': False, 'proof_acceptance': False,
         'full_port_complete': False, 'runtime_admission': False}
    if root:
        v['issuer'] = 'root'
    return v
mat_tree = ast.parse(buffers[active['materializer']['path']])
mat_sources = ast.literal_eval(next(n.value for n in mat_tree.body
    if isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'SOURCES' for t in n.targets)))
mat_required = {active['materializer']['path']: active['materializer']['sha256'],
                **{p: h for p, h in mat_sources.values()}}
fixture = str(E / '__fictional_d12_source_review__')
def mat_fixture(peer_path=None, root_path=None, peer_edit=None, root_edit=None):
    b = dict(buffers)
    peer_obj = rec(dict(mat_required))
    if peer_edit:
        peer_edit(peer_obj)
    peer = put(b, peer_path or fixture + '/mat-peer.json', peer_obj)
    root_obj = rec({**peer_obj['checked_files'], peer['path']: peer['sha256']}, True)
    root_obj['independent_source_review'] = peer
    if root_edit:
        root_edit(root_obj)
    root = put(b, root_path or fixture + '/mat-root.json', root_obj)
    p = copy.deepcopy(pending)
    p.update(materializer_peer=peer, materializer_root=root,
             materializer_peer_map_count=len(peer_obj['checked_files']),
             materializer_root_map_count=len(root_obj['checked_files']))
    return p, b
params, actual_buffers = mat_fixture()
original_params = copy.deepcopy(params)
original_buffers = dict(actual_buffers)
static = ns['static_packet'](params, actual_buffers)
need(params == original_params and actual_buffers == original_buffers, 'static API does not mutate supplied metadata or parameters')
need(set(static['held_files']) == {ns['DESTINATIONS'][k] for k in ['proposal', 'template', 'planner']}, 'exact three held static outputs')
config = json.loads(static['held_files'][ns['DESTINATIONS']['template']])
proposal = json.loads(static['held_files'][ns['DESTINATIONS']['proposal']])
need((len(config['known_source_anchors']), len(config['explicit_source_map_closures']),
      len(config['pending_pre_selection_descriptors'])) == (48, 16, 6), '48/16/6 configuration')
need(all(v is None for v in config['pending_pre_selection_descriptors'].values()), 'six pending values remain null')
need(all(config[k] == old_template[k] for k in old_template
         if k not in ['known_source_anchors', 'explicit_source_map_closures']), 'all other template fields conserved')
need(proposal['paths'] == choice['paths'] and all(proposal[k] == json.loads(buffers[fixed['old_proposal']['path']])[k]
     for k in proposal if k != 'paths'), 'only exact root-chosen proposal paths change')
known = config['known_source_anchors']
for key, ref in active.items():
    need(known[key] == ref and known['retained_D11_' + key] == old['known_source_anchors'][key], 'active and retained role ' + key)
for key in ['materializer_root', 'materializer_peer']:
    need(known[key] == params[key] and known['retained_D11_' + key] == old['known_source_anchors'][key], 'dynamic active and retained role ' + key)
for before, after in zip(old['explicit_source_map_closures'], config['explicit_source_map_closures'][:10]):
    changed = {k for k in before if before[k] != after[k]}
    expected = {'role'} if before['role'] in ns['MAP_ROLES'] else set()
    need(changed == expected, 'old authority row delta ' + before['role'])
carrier = {}
def merge(part):
    for p, h in part.items():
        assert p not in carrier or carrier[p] == h
        carrier[p] = h
merge(json.loads(actual_buffers[known['base_projection']['path']])['physical_input_refs'])
merge({v['path']: v['sha256'] for v in known.values()})
for row in config['explicit_source_map_closures']:
    assert row['descriptor'] == known[row['role']]
    value = json.loads(actual_buffers[row['descriptor']['path']])
    assert len(value['checked_files']) == row['declared_count']
    merge(value['checked_files'])
for key in ['downstream_component_peer', 'downstream_component_root']:
    ref = old['pending_pre_selection_descriptors'][key]
    merge({ref['path']: ref['sha256']})
    merge(json.loads(actual_buffers[ref['path']])['checked_files'])
need(len(old_sc) == 15721 and all(carrier.get(p) == h for p, h in old_sc.items()), 'all15721 original pairs retained in independently reconstructed carrier')
need(fixed['old_declaration']['path'] not in carrier and pending['root_path_choice']['path'] not in carrier, 'offline declaration and path choice not physically selected')
need(any(not p.startswith(str(R) + '/') for p in json.loads(buffers[active['combined_source_peer']['path']])['checked_files']), 'real combined map exercises legitimate outside-repository paths')
def conserved(old_raw, new_raw, names, label):
    old_tree, new_tree = ast.parse(old_raw), ast.parse(new_raw)
    old_functions = {n.name: ast.get_source_segment(old_raw.decode(), n) for n in old_tree.body if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
    new_functions = {n.name: ast.get_source_segment(new_raw.decode(), n) for n in new_tree.body if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
    need(old_functions == new_functions, label + ' function/class bytes conserved')
    for t in [old_tree, new_tree]:
        t.body = [n for n in t.body if not (isinstance(n, ast.Assign) and len(n.targets) == 1
                  and isinstance(n.targets[0], ast.Name) and n.targets[0].id in names)]
    need(ast.dump(old_tree, include_attributes=False) == ast.dump(new_tree, include_attributes=False), label + ' exact remaining AST conserved')
conserved(buffers[fixed['old_planner']['path']], static['held_files'][ns['DESTINATIONS']['planner']], {'TEMPLATE'}, 'planner')
def driver_fixture(peer_path=None, root_path=None, peer_edit=None, root_edit=None):
    p = copy.deepcopy(params)
    b = dict(actual_buffers)
    b.update(static['held_files'])
    three = {v['path']: v['sha256'] for v in static['descriptors'].values()}
    peer_obj = rec(three)
    if peer_edit:
        peer_edit(peer_obj)
    peer = put(b, peer_path or fixture + '/planner-peer.json', peer_obj)
    root_obj = rec({**three, peer['path']: peer['sha256']}, True)
    root_obj['independent_source_review'] = peer
    if root_edit:
        root_edit(root_obj)
    root = put(b, root_path or fixture + '/planner-root.json', root_obj)
    p.update(planner_source_peer=peer, planner_source_root=root)
    return p, b
dp, db = driver_fixture()
before_dp, before_db = copy.deepcopy(dp), dict(db)
driver = ns['driver_packet'](dp, db)
need(dp == before_dp and db == before_db, 'driver API does not mutate inputs')
need(set(driver['held_files']) == {ns['DESTINATIONS']['driver']}, 'one held driver output')
conserved(buffers[fixed['old_driver']['path']], driver['held_files'][ns['DESTINATIONS']['driver']], {'D', 'TEMPLATE', 'FIXED'}, 'driver')
dtree = ast.parse(driver['held_files'][ns['DESTINATIONS']['driver']])
dfixed = ast.literal_eval(next(n.value for n in dtree.body if isinstance(n, ast.Assign)
          and any(isinstance(t, ast.Name) and t.id == 'FIXED' for t in n.targets)))
need(all(dfixed[k] == old['pending_pre_selection_descriptors'][k]
         for k in ['downstream_component_peer', 'downstream_component_root']), 'driver downstream2 unchanged')
need(dfixed['selection_assembler_source'] == static['descriptors']['planner']
     and dfixed['selection_assembler_source_peer'] == dp['planner_source_peer']
     and dfixed['selection_assembler_source_root'] == dp['planner_source_root'], 'driver exact new source/peer/root descriptors')
def reject(label, fn):
    try:
        fn()
    except (ValueError, KeyError, TypeError) as ex:
        negatives.append({'case': label, 'rejected': True, 'exception': type(ex).__name__, 'message': str(ex)[:300]})
    else:
        unexpected.append(label)
        negatives.append({'case': label, 'rejected': False})
def static_case(p=None, b=None):
    return ns['static_packet'](p if p is not None else params, b if b is not None else actual_buffers)
def param_case(key, value):
    p = copy.deepcopy(params)
    p[key] = value
    return lambda: static_case(p)
reject('actual pending MAT parameters remain held', lambda: static_case(pending))
for key in ['materializer_root', 'materializer_peer']:
    for val in [None, {}, {'path': fixture + '/x.json', 'sha256': None}]:
        reject(key + ' malformed ' + repr(val), param_case(key, val))
for key in ['materializer_root_map_count', 'materializer_peer_map_count']:
    for val in [None, True, 0, -1, 1.0, 99999]:
        reject(key + ' invalid ' + repr(val), param_case(key, val))
for key in ['execution_authorization', 'proof_acceptance', 'full_port_complete']:
    for val in [True, 0]:
        reject(key + ' nonfalse ' + repr(val), param_case(key, val))
reject('wrong parameter schema', param_case('schema', 'wrong'))
p = copy.deepcopy(params); p['extra'] = False
reject('extra parameter key', lambda: static_case(p))
bad = dict(actual_buffers); bad[fixed['old_declaration']['path']] += b' '
reject('old declaration hash tamper', lambda: static_case(b=bad))
bad = dict(actual_buffers); del bad[active['combined_source_peer']['path']]
reject('missing actual combined peer bytes', lambda: static_case(b=bad))
for label, edit in [
    ('missing MAT implementation', lambda d: d['checked_files'].pop(active['materializer']['path'])),
    ('MAT proof flag', lambda d: d.update(proof_acceptance=True)),
    ('MAT pass integer', lambda d: d.update(source_review_passed=1)),
    ('MAT blocking findings', lambda d: d.update(blocking_findings=['fixture blocker'])),
    ('MAT invalid digest', lambda d: d['checked_files'].update({fixture + '/extra.py': 'g' * 64})),
    ('MAT noncanonical path', lambda d: d['checked_files'].update({str(R) + '/a/../bad.py': '0' * 64})),
    ('offline declaration leak', lambda d: d['checked_files'].update({fixed['old_declaration']['path']: fixed['old_declaration']['sha256']})),
    ('offline root choice leak', lambda d: d['checked_files'].update({pending['root_path_choice']['path']: pending['root_path_choice']['sha256']})),
    ('conflict with old selected pair', lambda d: d['checked_files'].update({next(iter(old_sc)): '0' * 64})),
    ('future capture output in map', lambda d: d['checked_files'].update({choice['paths']['capture']['ATTEMPT'] + '/outcome.json': '0' * 64})),
]:
    p, b = mat_fixture(peer_edit=edit)
    reject(label, lambda p=p, b=b: ns['static_packet'](p, b))
for label, edit in [
    ('wrong MAT root issuer', lambda d: d.update(issuer='peer')),
    ('MAT root/peer mismatch', lambda d: d.update(independent_source_review={'path': fixture + '/other.json', 'sha256': '0' * 64})),
]:
    p, b = mat_fixture(root_edit=edit)
    reject(label, lambda p=p, b=b: ns['static_packet'](p, b))
old_unused = next(p for p in old_sc if p.startswith(str(R / 'verification/cloud') + '/') and p not in buffers)
collision_paths = dict(ns['DESTINATIONS'])
collision_paths.update(old_selected=old_unused, root_choice=pending['root_path_choice']['path'],
    future_request=choice['paths']['capture']['REQUEST'],
    future_capture_child=choice['paths']['capture']['ATTEMPT'] + '/fixture-review.json',
    future_boundary_child=choice['paths']['boundary']['OUT'] + '/fixture-review.json',
    resolution_output=ns['D'] + '/source-resolution-observation-fixture/review.json')
for role in ['peer', 'root']:
    for name, target in collision_paths.items():
        p, b = mat_fixture(**{role + '_path': target})
        reject('MAT ' + role + ' path collision ' + name, lambda p=p, b=b: ns['static_packet'](p, b))
        p, b = driver_fixture(**{role + '_path': target})
        reject('planner ' + role + ' path collision ' + name, lambda p=p, b=b: ns['driver_packet'](p, b))
for role in ['peer', 'root']:
    p, b = driver_fixture(**{role + '_path': params['materializer_peer']['path']})
    reject('planner ' + role + ' collides with selected MAT peer', lambda p=p, b=b: ns['driver_packet'](p, b))
for label, edit in [
    ('planner peer extra entry', lambda d: d['checked_files'].update({fixture + '/extra.py': '0' * 64})),
    ('planner peer missing entry', lambda d: d['checked_files'].pop(ns['DESTINATIONS']['planner'])),
    ('planner peer pass false', lambda d: d.update(source_review_passed=False)),
]:
    p, b = driver_fixture(peer_edit=edit)
    reject(label, lambda p=p, b=b: ns['driver_packet'](p, b))
for label, edit in [
    ('planner root missing peer entry', lambda d: d['checked_files'].pop(fixture + '/planner-peer.json')),
    ('planner root extra entry', lambda d: d['checked_files'].update({fixture + '/extra.py': '0' * 64})),
    ('planner root wrong issuer', lambda d: d.update(issuer='peer')),
    ('planner root/peer mismatch', lambda d: d.update(independent_source_review={'path': fixture + '/other.json', 'sha256': '0' * 64})),
]:
    p, b = driver_fixture(root_edit=edit)
    reject(label, lambda p=p, b=b: ns['driver_packet'](p, b))
for target in static['held_files']:
    p, b = driver_fixture(); del b[target]
    reject('missing canonical static buffer ' + Path(target).name, lambda p=p, b=b: ns['driver_packet'](p, b))
    p, b = driver_fixture(); b[target] += b' '
    reject('changed canonical static buffer ' + Path(target).name, lambda p=p, b=b: ns['driver_packet'](p, b))
reject('duplicate JSON keys', lambda: ns['decode'](b'{"a":1,"a":2}'))
for value in [b'NaN', b'Infinity', b'-Infinity', b'1e9999']:
    reject('nonfinite JSON ' + value.decode(), lambda value=value: ns['decode'](value))
for value in ['text', bytearray(b'x')]:
    reject('mutable or nonbytes metadata ' + type(value).__name__, lambda value=value: ns['Memory']({'fixture': value}))
large = b'x' * (ns['MAX_LEAF'] + 1)
reject('metadata leaf cap', lambda: ns['Memory']({'fixture': large}))
del large
shared = b'x' * ns['MAX_LEAF']
reject('metadata aggregate cap shared memory fixture', lambda: ns['Memory']({str(i): shared for i in range(5)}))
del shared
need(all(a['actual_final_SC_count'] is None and a['actual_final_SC_bytes'] is None
     and a['canonical_outputs_written'] is False and a['runtime_admission'] is False
     and a['proof_acceptance'] is False and a['full_port_complete'] is False
     for a in [static['audit'], driver['audit']]), 'fixture API audits retain null final selection and false authority')
report = {
    'schema': 'promotion_v13_D12_builder_independent_memory_fixture_review_v1',
    'reviewer': '/root/capture_phase_recovery/phase_peer',
    'selected_builder': {'path': str(candidate), 'sha256': wanted_sha, 'bytes': len(source)},
    'review_source': {'path': str(Path(__file__)), 'sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest()},
    'source_review_passed': not unexpected,
    'blocking_findings': unexpected,
    'checked_source_metadata': checked,
    'positive_check_count': len(checks),
    'positive_checks': checks,
    'negative_case_count': len(negatives),
    'negative_cases': negatives,
    'real_combined900_901_maps_used': True,
    'all15721_old_pairs_retained_in_static_carrier_fixture': True,
    'prior_draft02_output_collision_finding_preserved': 'probe-draft02-tool-return.json',
    'fixture_review_records_are_fictional_and_in_memory_only': True,
    'positive_authority_fixture_JSON_saved': False,
    'generated_output_buffers_or_descriptors_saved': False,
    'canonical_outputs_written': False,
    'selected_payload_leaf_bytes_read_or_statted': False,
    'generated_planner_driver_MAT_or_provider_executed': False,
    'only_pure_builder_API_executed_in_restricted_namespace': True,
    'actual_final_SC_count': None,
    'actual_final_SC_bytes': None,
    'execution_authorization': False,
    'runtime_admission': False,
    'proof_acceptance': False,
    'full_port_complete': False,
}
result = (json.dumps(report, sort_keys=True, indent=2) + '\n').encode()
with output.open('xb') as f:
    f.write(result)
print(json.dumps({'path': str(output), 'sha256': hashlib.sha256(result).hexdigest(),
    'bytes': len(result), 'positive_checks': len(checks), 'negative_cases': len(negatives),
    'metadata_pins': len(checked), 'source_review_passed': not unexpected,
    'blocking_findings': unexpected, 'canonical_outputs_written': False}, sort_keys=True))
raise SystemExit(1 if unexpected else 0)
