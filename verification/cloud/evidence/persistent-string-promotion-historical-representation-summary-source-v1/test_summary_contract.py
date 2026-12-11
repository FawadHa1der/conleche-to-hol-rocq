"""Source/in-memory tests only. ALL summaries and payload facts are FICTIONAL.

Private-policy fixtures never authenticate or read archive/native payloads, and
never issue evidence that a real provider ran. Exact real source/policy files are
read solely to authenticate the contract and inspect frozen control flow.
"""
import ast
import copy
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / 'persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1'
SOURCE = HERE / 'summary_contract.py'
checks = []


def check(name, condition):
    if not condition:
        raise AssertionError(name)
    checks.append(name)


def refuses(name, call):
    try:
        call()
    except ValueError:
        checks.append(name)
    else:
        raise AssertionError(name + ': accepted')


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False).encode()


ns = {'__name__': 'private_fictional_summary_source_tests'}
exec(compile(SOURCE.read_bytes(), str(SOURCE), 'exec'), ns)
provider_raw = (BASE / 'provider.draft09.py').read_bytes()
policy_raw = (BASE / 'fixed-policy-v4.json').read_bytes()
check('exact provider09 source', sha(provider_raw) == ns['PROVIDER_SHA256'])
check('exact fixed policy-v4', sha(policy_raw) == ns['POLICY_SHA256'])
real_policy = ns['_load_policy'](policy_raw)
check('real policy closed map count', len(real_policy['G7']['map_contexts']) == 7)
check('real policy whole context count', len(real_policy['whole_map_contexts']) == 2)
check('real physical caps', real_policy['physical_limits'] == {
    'max_files': 16384, 'max_leaf_bytes': 268435456, 'max_total_bytes': 2147483648})
check('real reservation constants',
      real_policy['provider_budget']['permanent_index_reserve_bytes'] == ns['INDEX_BYTES'] and
      real_policy['provider_budget']['operation_work_reserve_bytes'] == ns['WORK_BYTES'])
check('real fixed post whole length', real_policy['whole_representations'][
    real_policy['fixed_post_replay']['whole_path']]['whole']['bytes'] == ns['FIXED_POST_DERIVED_BYTES'])

tree = ast.parse(provider_raw)
provider_cls = next(n for n in tree.body if isinstance(n, ast.ClassDef) and n.name == '_Provider')
methods = {n.name: n for n in provider_cls.body if isinstance(n, ast.FunctionDef)}
calls = lambda n, attr: [x for x in ast.walk(n) if isinstance(x, ast.Call) and
                        isinstance(x.func, ast.Attribute) and x.func.attr == attr]
check('fixed post exactly one metadata export', len(calls(methods['fixed_post_replay'], '_export')) == 1)
check('summary exactly one metadata export', len(calls(methods['summary'], '_export')) == 1)
check('summary exactly one accounting export', len(calls(methods['summary'], 'accounting')) == 1)
check('finish phase exactly one summary call', len(calls(methods['finish_phase'], 'summary')) == 1)
check('no other provider accounting calls', sum(len(calls(m, 'accounting')) for m in methods.values()) == 1)
for cls_name in ('_DigestScope', '_WholeMapScope'):
    cls = next(n for n in tree.body if isinstance(n, ast.ClassDef) and n.name == cls_name)
    check(cls_name + ' no metadata exports', not calls(cls, '_export'))
contract_ast = ast.parse(SOURCE.read_bytes())
check('validator imports only pure libraries', {n.names[0].name for n in contract_ast.body
    if isinstance(n, ast.Import)} == {'hashlib', 'json', 're'})
check('no provider or filesystem calls', not any(isinstance(n, ast.Call) and
    ((isinstance(n.func, ast.Name) and n.func.id in {'open', 'exec', 'eval', 'compile', 'create_owner', 'make_provider'}) or
     (isinstance(n.func, ast.Attribute) and n.func.attr in {'read_bytes', 'read_text', 'write_bytes', 'write_text', 'summary', 'accounting', 'begin_phase', 'finish_phase'}))
    for n in ast.walk(contract_ast)))

# The following policy, descriptors, digests, sizes, and provider summaries are
# deliberately private FICTIONAL fixtures. No byte content corresponds to them.
digest = '1' * 64
fake_sha = '2' * 64
pins = {'/fictional/base': digest}
sizes = {'/fictional/base': 13}
policy = {
    'required_physical_base': dict(pins),
    'G7': {'selected_logical_obligations': {
        '/fictional/member-a': {'sha256': '3' * 64},
        '/fictional/member-b': {'sha256': '4' * 64}}, 'map_contexts': {}},
    'whole_representations': {
        '/fictional/whole-a': {'whole': {'sha256': '5' * 64}},
        '/fictional/whole-b': {'whole': {'sha256': '6' * 64}}},
    'whole_map_contexts': {},
    'fixed_post_replay': {'expected_result_canonical_sha256': '7' * 64},
}
for i, tag in enumerate(sorted(real_policy['G7']['map_contexts'])):
    policy['G7']['map_contexts'][tag] = {
        'source_record': {'path': '/fictional/source-' + str(i), 'sha256': digest},
        'logical_map_canonical_sha256': str(i + 1) * 64,
        'selected_paths': [] if i in (2, 6) else ['/fictional/member-a', '/fictional/member-b']}
for tag, path, phases in (
    ('helper.bundle_checks.guard_validate_peer', '/fictional/whole-a',
     ['materializer.prepare', 'materializer.validate', 'guard.validate']),
    ('mat.portable_decoder_job.recipe_inputs', '/fictional/whole-b', ['materializer.prepare'])):
    policy['whole_map_contexts'][tag] = {
        'source_record': {'path': '/fictional/whole-source-' + str(len(policy['whole_map_contexts'])), 'sha256': digest},
        'logical_map_canonical_sha256': '8' * 64,
        'required_phases': phases,
        'represented_refs': {path: policy['whole_representations'][path]['whole']['sha256']}}


def fixture(mode, count=1, total=13):
    # Independently spelled expected data, not the implementation's constructors.
    phases_by_mode = {
        'prepare-only': ['materializer.prepare'],
        'prepare+validate': ['materializer.prepare', 'materializer.validate'],
        'guard-only': ['guard.validate']}
    phase_rows = {}
    for phase in phases_by_mode[mode]:
        maps, wholes = {}, {}
        for whole, specs, target in ((False, policy['G7']['map_contexts'], maps),
                                     (True, policy['whole_map_contexts'], wholes)):
            for tag, spec in sorted(specs.items()):
                if whole and phase not in spec['required_phases']:
                    continue
                represented = spec['represented_refs'] if whole else {
                    p: policy['G7']['selected_logical_obligations'][p]['sha256']
                    for p in spec['selected_paths']}
                target[tag] = {
                    'schema': 'promotion_v13_historical_' + ('whole_' if whole else '') + 'map_coverage_v1',
                    'policy_sha256': fake_sha, 'operation_tag': tag,
                    'source_record': dict(spec['source_record']),
                    'logical_map_sha256': spec['logical_map_canonical_sha256'],
                    'represented_pairs_sha256': sha(canonical(represented)),
                    'represented_count': len(represented),
                    'complete_represented_coverage': True, 'proof_acceptance': False,
                    'full_port_complete': False}
        phase_rows[phase] = {
            'maps': maps, 'whole_maps': wholes,
            'whole_refs': {p: s['whole']['sha256'] for p, s in sorted(policy['whole_representations'].items())},
            'post_result_sha256': '7' * 64, 'completed': True}
    n = len(phases_by_mode[mode])
    return {
        'schema': 'promotion_v13_historical_representation_summary_v1',
        'policy_sha256': fake_sha, 'g7_archive_verified': True, 'phases': phase_rows,
        'accounting': {'schema': 'promotion_v13_shared_operation_budget_accounting_v1',
            'physical_file_count': count, 'physical_bytes': total, 'index_reserved_bytes': 16777216,
            'operation_work_reserved_bytes': 0, 'derived_whole_reserved_bytes': 0,
            'charged_bytes': total + 16777216, 'retained_metadata_export_count': 2 * n,
            'retained_accounting_export_count': n, 'poisoned': False,
            'active_operation': None, 'active_scope': None, 'active_phase': None,
            'completed_phases': sorted(phases_by_mode[mode]),
            'current_filesystem_identity_claimed': False, 'proof_acceptance': False,
            'full_port_complete': False},
        'current_filesystem_identity': False, 'usable_as_origin': False,
        'proof_acceptance': False, 'full_port_complete': False}


def leaf_paths(value, prefix=()):
    if type(value) is dict:
        for k, v in value.items():
            yield from leaf_paths(v, prefix + (k,))
    elif type(value) is list:
        yield prefix
    else:
        yield prefix


def replace_at(value, path, replacement):
    value = copy.deepcopy(value)
    at = value
    for key in path[:-1]:
        at = at[key]
    at[path[-1]] = replacement
    return value


for mode in ('prepare-only', 'prepare+validate', 'guard-only'):
    good = fixture(mode)
    check('fictional positive ' + mode, ns['_validate'](good, policy, fake_sha, mode, 1, 13))
    for path in leaf_paths(good):
        current = good
        for key in path:
            current = current[key]
        if type(current) is bool:
            replacement = int(current)
        elif type(current) is int:
            replacement = float(current)
        elif type(current) is str:
            replacement = current + '!'
        elif current is None:
            replacement = 'unexpected-active'
        else:
            replacement = list(reversed(current)) + ['extra']
        bad = replace_at(good, path, replacement)
        refuses('fictional mutated ' + mode + ':' + '.'.join(path),
                lambda bad=bad, mode=mode: ns['_validate'](bad, policy, fake_sha, mode, 1, 13))
    for key in good:
        bad = copy.deepcopy(good)
        del bad[key]
        refuses('fictional missing top key ' + mode + ':' + key,
                lambda bad=bad, mode=mode: ns['_validate'](bad, policy, fake_sha, mode, 1, 13))
    bad = copy.deepcopy(good)
    bad['extra'] = False
    refuses('fictional extra summary key ' + mode,
            lambda bad=bad, mode=mode: ns['_validate'](bad, policy, fake_sha, mode, 1, 13))
    for phase in good['phases']:
        for bucket in ('maps', 'whole_maps', 'whole_refs'):
            for key in good['phases'][phase][bucket]:
                bad = copy.deepcopy(good)
                del bad['phases'][phase][bucket][key]
                refuses('fictional missing coverage ' + mode + ':' + phase + ':' + key,
                        lambda bad=bad, mode=mode: ns['_validate'](bad, policy, fake_sha, mode, 1, 13))

max_p = 1947615720
check('exact nominal ceiling', ns['_validate'](fixture('guard-only', 16384, max_p),
      policy, fake_sha, 'guard-only', 16384, max_p))
for count, total in ((16385, max_p), (16384, max_p + 1), (True, 13), (1, True),
                     (0, 13), (1, -1), (1, 13.0)):
    refuses('fictional census refusal ' + repr((count, total)),
            lambda count=count, total=total: ns['_check_census'](policy, count, total))
check('fictional pin census positive', ns['_physical_census'](policy, pins, sizes) == (1, 13))
for bad_pins, bad_sizes in (
    ({}, {}), (pins, {}), ({'/fictional/base': '9' * 64}, sizes),
    (pins, {'/fictional/base': True}), (pins, {'/fictional/base': -1}),
    (pins, {'/fictional/base': 268435457}),
    ({**pins, '/fictional/whole-a': '5' * 64}, {**sizes, '/fictional/whole-a': 1}),
    ({**pins, '/fictional/../bad': digest}, {**sizes, '/fictional/../bad': 1}),
    ({**pins, '/fictional/bad': 'X' * 64}, {**sizes, '/fictional/bad': 1})):
    refuses('fictional map refusal ' + repr(bad_sizes),
            lambda p=bad_pins, s=bad_sizes: ns['_physical_census'](policy, p, s))
expanded_pins = {**pins, '/fictional/addition': 'a' * 64}
expanded_sizes = {**sizes, '/fictional/addition': 17}
old, expanded = fixture('prepare-only'), fixture('prepare-only', 2, 30)
check('fictional separately validated expansion', ns['_compare'](
    old, expanded, policy, fake_sha, pins, sizes, expanded_pins, expanded_sizes))
for which in ('old-accounting', 'new-accounting', 'old-witness', 'new-witness', 'replaced-size'):
    a, b, sz = copy.deepcopy(old), copy.deepcopy(expanded), dict(expanded_sizes)
    if which == 'old-accounting': a['accounting']['physical_bytes'] += 1
    if which == 'new-accounting': b['accounting']['physical_bytes'] -= 1
    if which == 'old-witness': a['g7_archive_verified'] = False
    if which == 'new-witness': b['phases']['materializer.prepare']['post_result_sha256'] = '0' * 64
    if which == 'replaced-size': sz['/fictional/base'] = 14
    refuses('fictional comparator ' + which, lambda a=a, b=b, sz=sz: ns['_compare'](
        a, b, policy, fake_sha, pins, sizes, expanded_pins, sz))
refuses('fake policy blocked at public map API', lambda: ns['validate_summary'](
    old, policy_raw=canonical(policy), phase_mode='prepare-only', physical_pins=pins, physical_sizes=sizes))
refuses('fake policy blocked at public comparator', lambda: ns['compare_preparation_summaries'](
    old, expanded, policy_raw=canonical(policy), original_physical_pins=pins,
    original_physical_sizes=sizes, expanded_physical_pins=expanded_pins, expanded_physical_sizes=expanded_sizes))

result = {'schema': 'historical_representation_summary_source_checks_v1',
    'source_checks_passed': True, 'check_count': len(checks), 'checks': checks,
    'fixture_scope': 'All summaries, private policies, pin facts and sizes are fictional in-memory fixtures; no actual payload verification.',
    'checked_source_files': {str(p): sha(p.read_bytes()) for p in
        (SOURCE, Path(__file__).resolve(), BASE / 'provider.draft09.py', BASE / 'fixed-policy-v4.json')},
    'actual_provider_called': False, 'actual_payload_verification_performed': False,
    'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False}
with (HERE / 'source-checks.json').open('xb') as stream:
    stream.write((json.dumps(result, sort_keys=True, indent=2) + '\n').encode())
print(json.dumps({'source_checks_passed': True, 'check_count': len(checks),
                  'report_sha256': sha((HERE / 'source-checks.json').read_bytes())}, sort_keys=True))
