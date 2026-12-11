"""Independent bounded source/metadata and fictional summary-contract review.

Does not import or call the provider, read payloads, or issue runtime acceptance.
Only the authored pure summary validator is executed, using tiny fictional maps.
"""
import ast
import copy
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence')
AUTHOR = ROOT / 'persistent-string-promotion-historical-representation-summary-source-v1'
OWN = ROOT / 'persistent-string-promotion-historical-representation-summary-independent-v1'
PROVIDER = ROOT / 'persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1'
PROVIDER_SHA = 'b55630fa703309092b4cbbbf21e90287d89aca7ac570bfb652ac7fe0e5095ce3'
POLICY_SHA = 'de41922a25350051238bf6a196da734f0f357e28d9cc8497442f0bb1d24b4d43'
checked = {}
assertions = []


def need(value, label):
    if not value:
        raise AssertionError(label)
    assertions.append(label)


def raw(path, sha=None):
    path = Path(path)
    value = path.read_bytes()
    need(len(value) <= 16 * 2**20, 'finite metadata/source size ' + str(path))
    digest = hashlib.sha256(value).hexdigest()
    if sha is not None:
        need(digest == sha, 'exact source/metadata digest ' + str(path))
    checked[str(path)] = digest
    return value


def canon(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False).encode()


def h(value):
    return hashlib.sha256(canon(value)).hexdigest()


def reject(label, fn):
    try:
        fn()
    except (ValueError, TypeError, KeyError):
        assertions.append('refused: ' + label)
        return
    raise AssertionError('not refused: ' + label)


def coverage(policy, tag, spec, whole=False):
    refs = spec['represented_refs'] if whole else {
        path: policy['G7']['selected_logical_obligations'][path]['sha256']
        for path in spec['selected_paths']}
    return dict(schema='promotion_v13_historical_whole_map_coverage_v1' if whole else
                'promotion_v13_historical_map_coverage_v1', policy_sha256=POLICY_SHA,
                operation_tag=tag, source_record=copy.deepcopy(spec['source_record']),
                logical_map_sha256=spec['logical_map_canonical_sha256'],
                represented_pairs_sha256=h(refs), represented_count=len(refs),
                complete_represented_coverage=True, proof_acceptance=False,
                full_port_complete=False)


MODES = {'prepare-only': ['materializer.prepare'],
         'prepare+validate': ['materializer.prepare', 'materializer.validate'],
         'guard-only': ['guard.validate']}


def expected(policy, mode, count, total):
    """Independently transcribed from provider09 return sites, not author helpers."""
    names = MODES[mode]
    phases = {}
    for name in names:
        phases[name] = {
            'maps': {tag: coverage(policy, tag, spec)
                     for tag, spec in policy['G7']['map_contexts'].items()},
            'whole_maps': {tag: coverage(policy, tag, spec, True)
                           for tag, spec in policy['whole_map_contexts'].items()
                           if name in spec['required_phases']},
            'whole_refs': {path: spec['whole']['sha256']
                           for path, spec in policy['whole_representations'].items()},
            'post_result_sha256': policy['fixed_post_replay']['expected_result_canonical_sha256'],
            'completed': True}
    accounting = {
        'schema': 'promotion_v13_shared_operation_budget_accounting_v1',
        'physical_file_count': count, 'physical_bytes': total,
        'index_reserved_bytes': 16777216, 'operation_work_reserved_bytes': 0,
        'derived_whole_reserved_bytes': 0, 'charged_bytes': total + 16777216,
        'retained_metadata_export_count': 2 * len(names),
        'retained_accounting_export_count': len(names), 'poisoned': False,
        'active_operation': None, 'active_scope': None, 'active_phase': None,
        'completed_phases': sorted(names), 'current_filesystem_identity_claimed': False,
        'proof_acceptance': False, 'full_port_complete': False}
    return {'schema': 'promotion_v13_historical_representation_summary_v1',
            'policy_sha256': POLICY_SHA, 'g7_archive_verified': True,
            'phases': phases, 'accounting': accounting,
            'current_filesystem_identity': False, 'usable_as_origin': False,
            'proof_acceptance': False, 'full_port_complete': False}


def changed(value, path, replacement):
    value = copy.deepcopy(value)
    cursor = value
    for key in path[:-1]:
        cursor = cursor[key]
    cursor[path[-1]] = replacement
    return value


def main():
    need(len(sys.argv) == 4, 'three exact author SHA arguments')
    source_sha, manifest_sha, freeze_sha = sys.argv[1:]
    author_manifest = json.loads(raw(AUTHOR / 'manifest.json', manifest_sha))
    author_freeze = json.loads(raw(AUTHOR / 'freeze.json', freeze_sha))
    need(author_freeze['source'] == {'path': str(AUTHOR / 'summary_contract.py'), 'sha256': source_sha}
         and author_freeze['manifest'] == {'path': str(AUTHOR / 'manifest.json'), 'sha256': manifest_sha},
         'author freeze joins exact source and manifest')
    need(author_freeze['source_contract_checks_passed'] is True
         and author_freeze['execution_authorization'] is False
         and author_freeze['proof_acceptance'] is False
         and author_freeze['full_port_complete'] is False,
         'author source-only freeze scope')
    entries = author_manifest['files']
    need(type(entries) is dict and 1 <= len(entries) <= 64, 'finite exact author manifest')
    for path, value in entries.items():
        digest = value if type(value) is str else value['sha256']
        raw(path, digest)
    source = raw(AUTHOR / 'summary_contract.py', source_sha)
    provider_source = raw(PROVIDER / 'provider.draft09.py', PROVIDER_SHA)
    policy_raw = raw(PROVIDER / 'fixed-policy-v4.json', POLICY_SHA)
    policy = json.loads(policy_raw)
    tree = ast.parse(source)
    need(not any(isinstance(n, (ast.AsyncFunctionDef, ast.ClassDef)) for n in tree.body),
         'pure module has no classes/async lifecycle')
    calls = [n for n in ast.walk(tree) if isinstance(n, ast.Call)]
    need(not any(isinstance(n.func, ast.Name) and n.func.id in
                 {'open', 'exec', 'eval', 'compile', '__import__'} for n in calls),
         'validator source has no IO/dynamic execution calls')
    need(not any(isinstance(n.func, ast.Attribute) and n.func.attr in
                 {'read_bytes', 'read_text', 'write_bytes', 'write_text', 'open', 'stat', 'lstat',
                  'begin_phase', 'finish_phase', 'make_provider', 'create_owner'} for n in calls),
         'validator source has no filesystem/provider calls')
    ns = {'__name__': '_independent_pure_summary_contract_fixture'}
    exec(compile(source, str(AUTHOR / 'summary_contract.py'), 'exec'), ns)
    need(ns['POLICY_SHA256'] == POLICY_SHA and ns['PROVIDER_SHA256'] == PROVIDER_SHA,
         'fixed external provider and policy pins')
    need(ns['_load_policy'](policy_raw) == policy, 'public fixed policy accepts exact metadata')
    reject('modified real policy byte sequence', lambda: ns['_load_policy'](policy_raw + b' '))
    reject('non-bytes policy', lambda: ns['_load_policy'](policy_raw.decode()))

    # AST inspection only: the provider is never imported or executed.
    ptree = ast.parse(provider_source)
    provider_methods = {(cl.name, fn.name): fn for cl in ptree.body
                        if isinstance(cl, ast.ClassDef) for fn in cl.body
                        if isinstance(fn, ast.FunctionDef)}
    schema_keys = {}
    for key in [('_OperationBudget', 'accounting'), ('_DigestScope', 'finish'),
                ('_WholeMapScope', 'finish'), ('_Provider', 'summary')]:
        dictionaries = [node for node in ast.walk(provider_methods[key])
                        if isinstance(node, ast.Dict) and node.keys
                        and isinstance(node.keys[0], ast.Constant)
                        and node.keys[0].value == 'schema']
        need(len(dictionaries) == 1, 'one literal result schema ' + str(key))
        schema_keys[key] = {ast.literal_eval(k) for k in dictionaries[0].keys}
    real_projection = expected(policy, 'prepare-only', len(policy['required_physical_base']), 0)
    need(set(real_projection) == schema_keys[('_Provider', 'summary')], 'all nine summary fields')
    need(set(real_projection['accounting']) == schema_keys[('_OperationBudget', 'accounting')],
         'all seventeen accounting fields')
    for val in real_projection['phases']['materializer.prepare']['maps'].values():
        need(set(val) == schema_keys[('_DigestScope', 'finish')], 'all ten G7 coverage fields')
    for val in real_projection['phases']['materializer.prepare']['whole_maps'].values():
        need(set(val) == schema_keys[('_WholeMapScope', 'finish')], 'all ten whole coverage fields')
    need(len(policy['G7']['map_contexts']) == 7 and len(policy['whole_map_contexts']) == 2,
         'exact fixed seven G7 and two whole contexts')
    for mode in MODES:
        observed = ns['_expected_witness'](policy, POLICY_SHA, mode)
        own = expected(policy, mode, 1, 0)
        own.pop('accounting')
        need(observed == own, 'independent complete fixed-policy witness projection ' + mode)

    # This policy, all pins/sizes and all expected summaries are fictional.
    tiny = {'required_physical_base': {'/fictional/base': 'a' * 64},
            'whole_representations': {'/fictional/failed-whole': {'whole': {'sha256': 'b' * 64}},
                                      '/fictional/success-whole': {'whole': {'sha256': 'c' * 64}}},
            'G7': {'selected_logical_obligations': {'/fictional/member': {'sha256': 'd' * 64}},
                   'map_contexts': {}},
            'whole_map_contexts': {},
            'fixed_post_replay': {'expected_result_canonical_sha256': 'e' * 64}}
    for i in range(7):
        tiny['G7']['map_contexts']['map' + str(i)] = {
            'source_record': {'path': '/fictional/map' + str(i), 'sha256': 'f' * 64},
            'logical_map_canonical_sha256': str(i) * 64,
            'selected_paths': [] if i in (2, 6) else ['/fictional/member']}
    for tag, path, phases in [
            ('helper992', '/fictional/failed-whole', sum(MODES.values(), [])),
            ('mat20', '/fictional/success-whole', ['materializer.prepare'])]:
        tiny['whole_map_contexts'][tag] = {
            'source_record': {'path': '/fictional/' + tag, 'sha256': 'f' * 64},
            'logical_map_canonical_sha256': '1' * 64,
            'represented_refs': {path: tiny['whole_representations'][path]['whole']['sha256']},
            'required_phases': phases}
    pins, sizes = {'/fictional/base': 'a' * 64}, {'/fictional/base': 7}
    for mode in MODES:
        value = expected(tiny, mode, 1, 7)
        need(ns['_validate'](value, tiny, POLICY_SHA, mode, 1, 7) is True,
             'independent fictional completed summary ' + mode)
        need(ns['_expected_accounting'](mode, 1, 7) == value['accounting'],
             'closed schedule export/accounting counters ' + mode)
        for key in value:
            reduced = copy.deepcopy(value)
            del reduced[key]
            reject('missing summary key ' + mode + ':' + key,
                   lambda x=reduced, m=mode: ns['_validate'](x, tiny, POLICY_SHA, m, 1, 7))
        reject('extra summary field ' + mode,
               lambda v=dict(value, extra=False), m=mode: ns['_validate'](v, tiny, POLICY_SHA, m, 1, 7))
        for phase in MODES[mode]:
            for tag in tiny['G7']['map_contexts']:
                reduced = copy.deepcopy(value)
                del reduced['phases'][phase]['maps'][tag]
                reject('missing G7 including zero-coverage map ' + mode + ':' + tag,
                       lambda x=reduced, m=mode: ns['_validate'](x, tiny, POLICY_SHA, m, 1, 7))
            for key, substitute in [('completed', False), ('post_result_sha256', '0' * 64),
                                    ('whole_refs', {}), ('whole_maps', {})]:
                bad = changed(value, ['phases', phase, key], substitute)
                reject('phase witness mutation ' + mode + ':' + key,
                       lambda x=bad, m=mode: ns['_validate'](x, tiny, POLICY_SHA, m, 1, 7))
        for key, substitute in [('retained_metadata_export_count', 2 * len(MODES[mode]) + 1),
                                ('retained_accounting_export_count', len(MODES[mode]) + 1),
                                ('physical_file_count', True), ('physical_bytes', True),
                                ('charged_bytes', 7), ('index_reserved_bytes', 0),
                                ('operation_work_reserved_bytes', 50331648),
                                ('derived_whole_reserved_bytes', 132759064),
                                ('active_operation', 'summary'), ('active_scope', 'map0'),
                                ('active_phase', MODES[mode][0]), ('poisoned', True),
                                ('completed_phases', []), ('proof_acceptance', True)]:
            bad = changed(value, ['accounting', key], substitute)
            reject('accounting mutation ' + mode + ':' + key,
                   lambda x=bad, m=mode: ns['_validate'](x, tiny, POLICY_SHA, m, 1, 7))
        for key in ['proof_acceptance', 'full_port_complete', 'usable_as_origin',
                    'current_filesystem_identity']:
            bad = changed(value, [key], True)
            reject('summary authority mutation ' + mode + ':' + key,
                   lambda x=bad, m=mode: ns['_validate'](x, tiny, POLICY_SHA, m, 1, 7))
        for key, substitute in [('represented_count', False), ('represented_pairs_sha256', '0' * 64),
                                ('source_record', {'path': '/fictional/replay', 'sha256': 'f' * 64}),
                                ('logical_map_sha256', '9' * 64), ('complete_represented_coverage', 1),
                                ('policy_sha256', '0' * 64)]:
            bad = changed(value, ['phases', MODES[mode][0], 'maps', 'map0', key], substitute)
            reject('G7 typed binding mutation ' + mode + ':' + key,
                   lambda x=bad, m=mode: ns['_validate'](x, tiny, POLICY_SHA, m, 1, 7))
    reject('unknown phase mode', lambda: ns['_validate']({}, tiny, POLICY_SHA, 'other', 1, 7))
    need(ns['_physical_census'](tiny, pins, sizes) == (1, 7), 'tiny independent map census')
    ceiling = 2147483648 - 16777216 - 50331648 - 132759064
    need(ceiling == 1947615720, 'exact nominal replay ceiling arithmetic')
    need(ns['_check_census'](tiny, 1, ceiling) is None, 'census exact nominal boundary')
    reject('census one byte beyond nominal boundary', lambda: ns['_check_census'](tiny, 1, ceiling + 1))
    reject('boolean census count', lambda: ns['_check_census'](tiny, True, 7))
    reject('boolean census bytes', lambda: ns['_check_census'](tiny, 1, False))
    reject('count overflow', lambda: ns['_check_census'](tiny, 16385, 7))
    for path in ['/fictional/x/../bad', '/fictional//bad', 'relative', '/fictional/\\bad']:
        reject('noncanonical path ' + path,
               lambda p=path: ns['_physical_census'](tiny, dict(pins, **{p: '1' * 64}), dict(sizes, **{p: 1})))
    for size in [-1, True, 268435457, '7']:
        reject('invalid leaf size ' + repr(size),
               lambda s=size: ns['_physical_census'](tiny, pins, {'/fictional/base': s}))
    reject('missing fixed base', lambda: ns['_physical_census'](tiny, {'/fictional/other': 'a' * 64}, {'/fictional/other': 7}))
    reject('physical logical whole', lambda: ns['_physical_census'](
        tiny, dict(pins, **{'/fictional/failed-whole': 'b' * 64}),
        dict(sizes, **{'/fictional/failed-whole': 1})))
    reject('size-map omission', lambda: ns['_physical_census'](tiny, pins, {}))
    reject('invalid digest', lambda: ns['_physical_census'](tiny, {'/fictional/base': 'A' * 64}, sizes))

    # Exact source public wrappers, with only their fixed policy loader replaced
    # by an explicit private fictional fixture loader. Real loader checked above.
    ns['_load_policy'] = lambda _: tiny
    original = expected(tiny, 'prepare-only', 1, 7)
    expanded_pins = dict(pins, **{'/fictional/new': '2' * 64})
    expanded_sizes = dict(sizes, **{'/fictional/new': 11})
    expanded = expected(tiny, 'prepare-only', 2, 18)
    kwargs = dict(policy_raw=b'fictional only', original_physical_pins=pins,
                  original_physical_sizes=sizes, expanded_physical_pins=expanded_pins,
                  expanded_physical_sizes=expanded_sizes)
    need(ns['validate_summary'](original, policy_raw=b'fictional only', phase_mode='prepare-only',
                               physical_pins=pins, physical_sizes=sizes) is True,
         'public map wrapper exact source with private fictional loader')
    need('validate_summary_census' not in ns, 'no public census-only API')
    public_functions = {n.name for n in tree.body
                        if isinstance(n, ast.FunctionDef) and not n.name.startswith('_')}
    need(public_functions == {'validate_summary', 'compare_preparation_summaries'},
         'both public APIs require complete per-path maps')
    need(ns['compare_preparation_summaries'](original, expanded, **kwargs) is True,
         'physical expansion preserves validated complete logical witness')
    for position in (0, 1):
        values = [copy.deepcopy(original), copy.deepcopy(expanded)]
        values[position]['accounting']['charged_bytes'] += 1
        reject('comparator validates accounting side ' + str(position),
               lambda v=values: ns['compare_preparation_summaries'](*v, **kwargs))
        values = [copy.deepcopy(original), copy.deepcopy(expanded)]
        values[position]['phases']['materializer.prepare']['completed'] = False
        reject('comparator validates witness side ' + str(position),
               lambda v=values: ns['compare_preparation_summaries'](*v, **kwargs))
    for field, replacement in [('expanded_physical_pins', dict(expanded_pins, **{'/fictional/base': '3' * 64})),
                               ('expanded_physical_sizes', dict(expanded_sizes, **{'/fictional/base': 8}))]:
        altered = dict(kwargs, **{field: replacement})
        reject('comparator original subset preservation ' + field,
               lambda k=altered: ns['compare_preparation_summaries'](original, expanded, **k))
    need('_physical_census' in ast.get_source_segment(source.decode(), next(
        n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == 'validate_summary')),
        'map entrypoint unconditionally uses complete-map census')
    need('validate_summary_census' not in ast.get_source_segment(source.decode(), next(
        n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == 'validate_summary')),
        'no weaker census fallback from map entrypoint')

    result = {'schema': 'promotion_v13_historical_representation_summary_independent_source_review_v1',
              'source_review_passed': True, 'blocking_findings': [],
              'author_source': {'path': str(AUTHOR / 'summary_contract.py'), 'sha256': source_sha},
              'author_manifest': {'path': str(AUTHOR / 'manifest.json'), 'sha256': manifest_sha},
              'author_freeze': {'path': str(AUTHOR / 'freeze.json'), 'sha256': freeze_sha},
              'checked_files': checked, 'check_count': len(assertions), 'checks': assertions,
              'exact_closed_schedule_counters': {'prepare-only': [2, 1], 'prepare+validate': [4, 2], 'guard-only': [2, 1]},
              'scope': 'Pure source and JSON metadata; fictional validator tests, no provider import/call, filesystem payload read, or physical authenticity inference.',
              'limitations': ['Caller must independently authenticate complete per-path physical pin and size maps; validator reads no payload bytes.',
                             'Exact counters require the closed schedule with no additional public summary/accounting calls.',
                             'Nominal raw/index/work/derived inequality is not a Python heap/RSS bound.',
                             'Summary contract consistency does not prove provider execution or accept any proof.'],
              'provider_executed': False, 'actual_payload_read': False,
              'integrated_source_review_passed': False, 'execution_authorization': False,
              'proof_acceptance': False, 'full_port_complete': False}
    output = OWN / 'review.json'
    with output.open('xb') as stream:
        stream.write(json.dumps(result, indent=2, sort_keys=True).encode() + b'\n')
    print(json.dumps({'source_review_passed': True, 'check_count': len(assertions),
                      'checked_files': len(checked), 'review': {'path': str(output),
                      'sha256': hashlib.sha256(output.read_bytes()).hexdigest()}}))


if __name__ == '__main__':
    main()
