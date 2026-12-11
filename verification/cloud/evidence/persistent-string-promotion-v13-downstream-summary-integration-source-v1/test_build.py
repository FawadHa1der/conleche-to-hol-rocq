"""Pure source/in-memory fixtures: never execute a consumer main or provider."""
import ast
import copy
import hashlib
import json
from pathlib import Path
from types import SimpleNamespace

H = Path(__file__).resolve().parent
E = H.parent
checks = []


def check(label, value):
    if not value: raise AssertionError(label)
    checks.append(label)


def refuses(label, function):
    try: function()
    except (ValueError, KeyError, TypeError): checks.append(label)
    else: raise AssertionError(label + ' accepted')


def load_source(path):
    raw = path.read_bytes()
    check('bounded source ' + path.name, len(raw) <= 16 * 2**20)
    ns = {'__name__': '_private_fictional_downstream_test', '__file__': str(path)}
    exec(compile(raw, str(path), 'exec'), ns)
    return ns, raw


ns, builder = load_source(H / 'build.py')
components = {
    'compact_builder': (E / 'persistent-string-promotion-targeted-compact-metadata-source-v1/build.py').read_bytes(),
    'compact_fragment': (E / 'persistent-string-promotion-targeted-compact-metadata-source-v1/compact_metadata.py').read_bytes(),
    'retained_summary': (H / 'retained_summary.py').read_bytes(),
    'integration_fragments': (H / 'integration_fragments.py').read_bytes()}
baselines = {
    'capture': E / 'persistent-string-promotion-boundary-preparation-source-v8/prepare.py',
    'boundary': E / 'persistent-string-promotion-final-boundary-review-source-v6/review.py',
    'writer': E / 'persistent-string-promotion-gate-materialization-source-v5/materialize.py'}
raws = {role: path.read_bytes() for role, path in baselines.items()}
pending = ns['pending_parameters']()
for role in baselines:
    refuses('pending exact descriptors block ' + role,
            lambda role=role: ns['build_role'](role, raws[role], components, pending))

# FICTIONAL source bindings; no candidate is saved or executed. The chosen paths
# need not exist, and the fixture hashes do not claim authenticated actual inputs.
p = copy.deepcopy(pending)
prefix = str(E / 'FICTIONAL_PRIVATE_SUMMARY_INTEGRATION_FIXTURE')
ref = lambda name: {'path': prefix + '/' + name, 'sha256': 'a' * 64}
for name in ns['DEPENDENCIES']: p['dependencies'][name] = ref(name + '.json')
p['dependencies']['materializer'] = ref('materialize.py')
p['physical_selection_count'] = 15311
p['physical_selection_bytes'] = 1857824235
for role, names in ns['PATH_SLOTS'].items():
    p['paths'][role] = {name: prefix + '/' + role + '/' + name.lower() for name in names}
p['paths']['capture']['DEST'] = prefix + '/bindings'
p['paths']['writer']['DEST'] = prefix + '/bindings'
p['paths']['capture']['BINDING'] = p['dependencies']['physical_selection']['path']
p['paths']['boundary']['SELF'] = p['paths']['boundary']['HERE'] + '/review.py'
p['paths']['boundary']['REPORT'] = p['paths']['boundary']['OUT'] + '/independent-final-boundary-review.json'
p['paths']['writer']['REPORT'] = p['paths']['boundary']['REPORT']
p['paths']['writer']['CAPSULE'] = p['paths']['boundary']['CAPSULE']
p['paths']['writer']['PREPARATION_ACCEPTANCE'] = p['paths']['boundary']['ROOT_PREPARATION_ACCEPTANCE']
p['paths']['boundary']['GATE'] = prefix + '/bindings/root-one-shot-gate.json'
for name in ns['SOURCE_RETARGETS']: p['boundary_sources'][name] = ref(name + '.py')
p['boundary_sources']['builder'] = p['dependencies']['materializer']
p['boundary_sources']['preparation'] = {'path': p['paths']['capture']['SELF'], 'sha256': 'a' * 64}
p['boundary_additional_controls'] = {d['path']: d['sha256'] for d in p['dependencies'].values()}
p['boundary_reviewer'] = 'fictional_source_fixture_only'
generated = {}
records = {}
for role in baselines:
    generated[role], records[role] = ns['build_role'](role, raws[role], components, p)
    check('fictional held source parses ' + role, isinstance(ast.parse(generated[role]), ast.Module))
    check('conservation ' + role, records[role]['remaining_AST_unchanged'] and records[role]['other_inherited_definitions_byte_identical'])
    check('no execution authority ' + role, records[role]['execution_authorization'] is False)
    check('no provider call additions ' + role, records[role]['provider_calls_added'] is False)
    for name in ('MAX_FILES', 'MAX_LEAF', 'MAX_TOTAL') if role != 'boundary' else ('MIN_HEADROOM',):
        a = ns['_assignment_nodes'](raws[role].decode())[name]
        b = ns['_assignment_nodes'](generated[role].decode())[name]
        check('unchanged resource constant ' + role + ':' + name, ast.dump(a.value) == ast.dump(b.value))
    if role != 'boundary':
        fields = ast.literal_eval(ns['_assignment_nodes'](generated[role].decode())['PREPARATION_FIELDS'].value)
        old = ast.literal_eval(ns['_assignment_nodes'](raws[role].decode())['PREPARATION_FIELDS'].value)
        check('one extra preparation field ' + role, fields.split() == old.split() + ['historical_representation'])
    for name in ('encode', 'envelope'):
        a, b = ns['_definitions'](raws[role].decode())[name], ns['_definitions'](generated[role].decode())[name]
        check('unchanged global serializer ' + role + ':' + name,
              ast.get_source_segment(raws[role].decode(), a) == ast.get_source_segment(generated[role].decode(), b))
    check('compact save count ' + role, len([n for n in ast.walk(ns['_definitions'](generated[role].decode())['main'])
          if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == 'save_compact_metadata']) == (1 if role == 'boundary' else 3))

# Role-specific readiness: capture does not wait on its own future source hash
# inside boundary SOURCES. All common reviewed descriptors still remain required.
capture_only = copy.deepcopy(p)
capture_only['boundary_sources'] = {name: None for name in ns['SOURCE_RETARGETS']}
capture_only['boundary_additional_controls'] = None
capture_only['boundary_reviewer'] = None
for role in ('boundary', 'writer'):
    capture_only['paths'][role] = {name: None for name in ns['PATH_SLOTS'][role]}
check('no capture-to-boundary source cycle', ns['build_role']('capture', raws['capture'], components, capture_only)[0] == generated['capture'])
for dependency in ns['DEPENDENCIES']:
    bad = copy.deepcopy(p); bad['dependencies'][dependency] = None
    refuses('unresolved dependency ' + dependency, lambda bad=bad: ns['build_role']('capture', raws['capture'], components, bad))
for slot in ns['PATH_SLOTS']['capture']:
    bad = copy.deepcopy(p); bad['paths']['capture'][slot] = None
    refuses('unresolved capture path ' + slot, lambda bad=bad: ns['build_role']('capture', raws['capture'], components, bad))
for key, val in (('physical_selection_count', True), ('physical_selection_count', 16384),
                 ('physical_selection_bytes', True), ('physical_selection_bytes', 2**31 + 1)):
    bad = copy.deepcopy(p); bad[key] = val
    refuses('typed selection bound ' + repr((key, val)), lambda bad=bad: ns['build_role']('capture', raws['capture'], components, bad))
bad = copy.deepcopy(p)
bad['paths']['capture']['ATTEMPT'] = '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-v9'
refuses('old current output rejected', lambda: ns['build_role']('capture', raws['capture'], components, bad))
for name in components:
    bad_components = dict(components); bad_components[name] += b'\n'
    refuses('changed frozen component ' + name, lambda bad_components=bad_components: ns['build_role']('capture', raws['capture'], bad_components, p))
refuses('changed original baseline', lambda: ns['build_role']('capture', raws['capture'] + b'\n', components, p))

# Exact integrated loader: only two pinned retained byte strings are authenticated
# and compiled. It never opens their current filesystem paths or calls provider.
shared, _ = load_source(H / 'retained_summary.py')
shared.update(need=ns['need'], hashlib=hashlib, HISTORICAL_SUMMARY_SOURCE=ns['SUMMARY_SOURCE'], HISTORICAL_SUMMARY_POLICY=ns['POLICY'])
source_path = Path(ns['SUMMARY_SOURCE']['path']); policy_path = Path(ns['POLICY']['path'])
buf = {str(source_path): source_path.read_bytes(), str(policy_path): policy_path.read_bytes()}
pins = {d['path']: d['sha256'] for d in (ns['SUMMARY_SOURCE'], ns['POLICY'])}
api, policy_bytes = shared['historical_summary_api'](pins, buf)
check('exact retained loader public API', callable(api['validate_summary']) and callable(api['compare_preparation_summaries']))
check('policy bytes same object', policy_bytes is buf[str(policy_path)])
check('loader no filesystem methods', not any(isinstance(n, ast.Call) and
      isinstance(n.func, ast.Attribute) and n.func.attr in ('read_bytes', 'read_text', 'open', 'stat', 'lstat')
      for n in ast.walk(ast.parse(components['retained_summary']))))
for key in buf:
    altered = dict(buf); altered[key] += b'\n'
    refuses('loader refuses modified bytes ' + key, lambda altered=altered: shared['historical_summary_api'](pins, altered))
refuses('loader refuses incomplete map', lambda: shared['historical_summary_api']({}, buf))
check('subset sizes include supplied history', shared['historical_summary_sizes']({'/fictional/history': 'x'}, {'/fictional/history': b'abc', '/fictional/other': b'z'}) == {'/fictional/history': 3})

# Wiring-only fictional call fixtures. Stub APIs below record arguments; they do
# not validate or manufacture any real provider evidence. Real summary semantics
# are covered independently in the frozen summary component's private fixtures.
fragments, _ = load_source(H / 'integration_fragments.py')
calls = []
fake_api = {
    'validate_summary': lambda *a, **k: calls.append(('validate', a, k)) or True,
    'compare_preparation_summaries': lambda *a, **k: calls.append(('compare', a, k)) or True}
fragments.update(need=ns['need'], historical_summary_api=lambda pins, buffers: (fake_api, b'fictional-policy'),
                 historical_summary_sizes=shared['historical_summary_sizes'])
fragments['validate_materialized_summary']({'checked_boundary': {'historical_representation': {'fictional': True}}},
                                           {'/fictional/history': 'x'}, {'/fictional/history': b'abc'})
check('nested materialized phase wiring', calls[-1][2]['phase_mode'] == 'prepare+validate')
check('nested materialized same pin map', calls[-1][2]['physical_sizes'] == {'/fictional/history': 3})
writer_main = ns['_definitions'](generated['writer'].decode())['main']
materialize = [n for n in ast.walk(writer_main) if isinstance(n, ast.Call) and
    isinstance(n.func, ast.Subscript) and isinstance(n.func.value, ast.Name) and n.func.value.id == 'module' and
    isinstance(n.func.slice, ast.Constant) and n.func.slice.value == 'materialize'][0]
check('writer passes exact returned tuple', len(materialize.keywords) == 1 and materialize.keywords[0].arg == 'prepared_context' and
      isinstance(materialize.keywords[0].value, ast.Name) and materialize.keywords[0].value.id == 'returned')
capture_fn = ns['_definitions'](generated['capture'].decode())['full_prepare']
check('capture uses returned Memory', 'memory=returned[1]' in ast.get_source_segment(generated['capture'].decode(), capture_fn))
for role in ('boundary', 'writer'):
    fn = ns['_definitions'](generated[role].decode())[ns['ROLE_METHOD'][role]]
    source = ast.get_source_segment(generated[role].decode(), fn)
    check('original census is complete map ' + role, "original_physical_pins=original['complete_input_refs']" in source)
    check('no second provider summary ' + role, '.summary(' not in source and '.finish_phase(' not in source)

report = {'schema': 'promotion_v13_downstream_summary_source_checks_v1',
    'source_checks_passed': True, 'check_count': len(checks), 'checks': checks,
    'fictional_parameters_and_stubs_only': True, 'actual_consumer_main_called': False,
    'actual_provider_called': False, 'actual_payload_verification_performed': False,
    'generated_candidates_written': False, 'operational_paths_written': False,
    'derivations': records,
    'in_memory_fictional_candidate_sha256': {role: hashlib.sha256(raw).hexdigest() for role, raw in generated.items()},
    'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False}
with (H / 'source-checks.json').open('xb') as stream:
    stream.write((json.dumps(report, sort_keys=True, indent=2) + '\n').encode())
with (H / 'PARAMETERS.pending.json').open('xb') as stream:
    stream.write((json.dumps(pending, sort_keys=True, indent=2) + '\n').encode())
print(json.dumps({'source_checks_passed': True, 'check_count': len(checks),
                  'report_sha256': hashlib.sha256((H / 'source-checks.json').read_bytes()).hexdigest()}, sort_keys=True))
