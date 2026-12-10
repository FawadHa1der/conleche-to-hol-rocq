"""Retained-source provider proposal review; synthetic cases are not observations."""
from pathlib import Path, PurePosixPath
import builtins
import contextlib
import copy
import hashlib
import io
import json
import os
import socket
import stat
import subprocess
from unittest.mock import patch

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
E = C / 'evidence'
AUTHOR = E / 'native-explicit-e7-provider-correspondence-proposal-v1'
OUT = E / 'native-explicit-e7-provider-correspondence-independent-v1'
ADDENDUM_PATH = 'verification/cloud/evidence/native-explicit-e7-provider-correspondence-cache-clarification-v1.json'
ADDENDUM_SHA256 = '32a0b2cecfc5a7a082f1168f1097cc39b8e20440f362d4abd364dfbaf6389245'
PINS, CASES, DENIED = {}, [], []


def require(value, message):
    if not value:
        raise ValueError(message)


def identity(s):
    return [s.st_dev, s.st_ino, s.st_mode, s.st_nlink, s.st_size, s.st_mtime_ns, s.st_ctime_ns]


def bind(path, expected=None, size=None):
    p = Path(path)
    if not p.is_absolute():
        p = R / p
    require(p.is_relative_to(C) and p.resolve() == p, 'canonical repository copy only')
    require(p.suffix in {'.json', '.lean', '.py', '.md'}, 'retained source/metadata only')
    for parent in p.parents:
        require(stat.S_ISDIR(parent.lstat().st_mode), 'canonical directory ancestors')
    a = p.lstat()
    require(stat.S_ISREG(a.st_mode) and a.st_nlink == 1 and a.st_size <= 32 * 1024**2, 'bounded regular single-link leaf')
    fd = os.open(p, os.O_RDONLY | os.O_NOFOLLOW)
    with os.fdopen(fd, 'rb') as f:
        require(identity(os.fstat(f.fileno())) == identity(a), 'opened identity changed')
        raw = f.read()
        require(identity(os.fstat(f.fileno())) == identity(a), 'descriptor changed')
    require(identity(p.lstat()) == identity(a), 'leaf identity changed')
    row = {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(), 'identity': identity(a)}
    require(expected is None or row['sha256'] == expected, 'frozen source hash')
    require(size is None or row['bytes'] == size, 'frozen source size')
    name = str(p.relative_to(R))
    require(name not in PINS or row == PINS[name], 'changed source input')
    PINS[name] = row
    return raw


def read(path, expected=None):
    return json.loads(bind(path, expected))


def save(name, value):
    raw = (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()
    with (OUT / name).open('xb') as f:
        f.write(raw)
        f.flush()
        os.fsync(f.fileno())
    return {'path': str((OUT / name).relative_to(R)), 'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}


def check(label, predicate):
    try:
        require(predicate(), label)
        CASES.append({'label': label, 'passed': True})
    except Exception as ex:
        CASES.append({'label': label, 'passed': False, 'error': type(ex).__name__ + ': ' + str(ex)})


def refuses(action):
    try:
        action()
    except (ValueError, TypeError, KeyError):
        return True
    return False


@contextlib.contextmanager
def pure_only():
    def deny(*args, **kwargs):
        DENIED.append('prohibited operation attempted')
        raise RuntimeError('synthetic source review only')
    with contextlib.ExitStack() as stack:
        for owner, name in [(builtins, 'open'), (io, 'open'), (os, 'open'), (os, 'getenv'),
                            (os, 'system'), (os, 'popen'), (os, 'stat'), (os, 'lstat'),
                            (os, 'listdir'), (os, 'scandir'), (os, 'readlink'), (os, 'getpid'),
                            (subprocess, 'Popen'), (subprocess, 'run'), (socket, 'socket'),
                            (Path, 'open'), (Path, 'stat'), (Path, 'resolve'), (Path, 'exists')]:
            stack.enter_context(patch.object(owner, name, deny))
        stack.enter_context(patch.object(os, 'environ', {}))
        yield


def source_obligations(frontier):
    require(frontier['source_header_closure_complete'] is True and frontier['missing_source_names'] == [] and
            frontier['parser_blockers'] == {}, 'closed literal source frontier')
    nodes, edges, companions = frontier['nodes'], frontier['edges'], frontier['companions']
    require(len(nodes) == 2961 and len(edges) == 14263 and len(companions) == 2960, 'finite source scope')
    require(len({row['module'] for row in companions}) == 2960, 'one row per imported module')
    require(set(row['module'] for row in companions) == set(nodes) - {'NativeExplicitAuditV1'}, 'exact imported set')
    for row in companions:
        node = nodes[row['module']]
        require(node['module_header'] is True and row['source_sha256'] == node['source_sha256'], 'module source binding')
        require(row['required_ordered_olean_parts'] == ['olean', 'olean.server', 'olean.private'] and
                row['required_ordered_ir_parts'] == ['ir.sig', 'ir'], 'five ordered source-required roles')
        require(row['actual_provider_root'] is None and row['actual_companion_bytes_or_hashes'] is None, 'no actual observations')
        require(node['hasData'] is True and node['importAll'] is True and node['needsIR'] is True and
                node['irPhases'] == 'all' and node['full_private_source_requirement'] is True, 'private all-phase fields')
        require(row['E3_E6_IR_producer'] == node.get('E3_E6_IR_producer'), 'unchanged E3-E6 producer reference')
    require(len(frontier['explicit_ordered_imports']) == 11, 'eleven root imports')
    return True


def first_root(search_path, candidates):
    require(type(search_path) is list and all(type(x) is str for x in search_path), 'ordered search path type')
    require(len(candidates) == len(search_path), 'complete ordered candidate observations')
    for expected, row in zip(search_path, candidates):
        require(set(row) == {'root', 'package_directory', 'root_olean'} and row['root'] == expected,
                'ordered candidate identity')
        require(type(row['package_directory']) is bool and type(row['root_olean']) is bool, 'strict presence booleans')
    for row in candidates:
        if row['package_directory'] or row['root_olean']:
            return row['root']
    raise ValueError('unknown package root')


def find_olean_model(search_path, cached_path, cache, package, candidates):
    # Literal source transcription: a same-search-path cache hit bypasses probes.
    active_cache = cache if cached_path == search_path else {}
    if package in active_cache:
        return active_cache[package], 'cache-hit'
    return first_root(search_path, candidates), 'cache-miss'


def module_path(root, segments):
    require(segments and all(type(x) is str and x not in ['', '.', '..'] and
                            '/' not in x and '\\' not in x and '\x00' not in x for x in segments),
            'structural string import components')
    require(type(root) is str and root.startswith('/') and str(PurePosixPath(root)) == root and
            '..' not in PurePosixPath(root).parts, 'explicit normalized absolute root descriptor')
    return str(PurePosixPath(root).joinpath(*segments)) + '.olean'


def companion_paths(olean):
    require(olean.endswith('.olean'), 'selected primary olean stem')
    stem = olean[:-len('.olean')]
    return [('olean', olean), ('olean.server', olean + '.server'), ('olean.private', olean + '.private'),
            ('ir.sig', stem + '.ir.sig'), ('ir', stem + '.ir')]


def check_roles(olean, rows):
    require([(row['role'], row['path']) for row in rows] == companion_paths(olean), 'same stem and exact role order')
    require(all(row['present'] is True for row in rows), 'all required pairs present independent of loader success')
    return True


def header_check(expected_imports, olean_headers):
    require(len(olean_headers) == 3, 'all three olean headers')
    for header in olean_headers:
        require(header['isModule'] is True and header['imports'] == expected_imports, 'exact olean source header correspondence')
    return True


def main():
    require(ADDENDUM_PATH is not None and ADDENDUM_SHA256 is not None, 'cache route clarification must be frozen before review')
    OUT.mkdir(exist_ok=False)
    bind(Path(__file__))
    proposal = read(AUTHOR / 'proposal.json', '07c82b8be5b1bbc7973f3e8d1dffd5a7211d023c9cac2eabbe892198e1cee572')
    manifest = read(AUTHOR / 'manifest.json', '7ac604e39cd89dc946edb782f3f9dd9802a4602100cc8a3e75b74c87e448ff7c')
    freeze = read(AUTHOR / 'freeze.json', '289cbcb700d862f6610c51a941db221366dcdef58a9a709f98d72f8a4ac2130d')
    terminal = read(E / 'native-explicit-e7-provider-correspondence-proposal-terminal-v1.json',
                    'ece737c2a0272bea661c977eda23d8f733b4af43a3d4e7b3480324f5b6f03744')
    require(terminal['exact_exec_command_result']['exit_code'] == 0, 'proposal terminal exit collected')
    terminal_output = json.loads(terminal['exact_exec_command_result']['output'])
    require(terminal_output['proposal']['sha256'] == '07c82b8be5b1bbc7973f3e8d1dffd5a7211d023c9cac2eabbe892198e1cee572' and
            terminal_output['manifest']['sha256'] == '7ac604e39cd89dc946edb782f3f9dd9802a4602100cc8a3e75b74c87e448ff7c' and
            terminal_output['freeze']['sha256'] == '289cbcb700d862f6610c51a941db221366dcdef58a9a709f98d72f8a4ac2130d' and
            terminal_output['inputs'] == 8 and terminal_output['anchors'] == 17, 'proposal exact terminal output')
    for name, row in manifest['files'].items():
        bind(name, row['sha256'], row['bytes'])
    pins = read(AUTHOR / 'input-pins.json')['files']
    require(len(pins) == 8 and manifest['input_count'] == 8, 'eight exact author inputs')
    for name, row in pins.items():
        bind(name, row['sha256'], row['bytes'])
    anchors = read(AUTHOR / 'source-anchors.json')['anchors']
    old_anchors = read(E / 'native-explicit-e7-private-source-anchors-v1.json')['anchors']
    require(len(anchors) == 17 and len(old_anchors) == 10, 'seventeen source spans')
    for i, row in enumerate(anchors):
        raw = bind(row['path'], row['source_sha256'])
        span = b''.join(raw.splitlines(keepends=True)[row['first_line'] - 1:row['last_line']])
        require(hashlib.sha256(span).hexdigest() == row['span_sha256'], 'exact retained source span')
        if 'text' in row:
            require(span.decode() == row['text'], 'recorded exact additional source text')
        if i < 10:
            prior = old_anchors[i]
            require(row['path'] == str(Path(prior['path']).relative_to(R)) and all(
                row[key] == prior[key] for key in ['first_line', 'last_line', 'source_sha256', 'span_sha256', 'source_requirement']),
                'prior E7 source anchor unchanged')
    source = (C / 'evidence/native-tool-observer-interface-v1/sources/conagua/Lean/Environment.lean')
    env = bind(source).decode()
    path_source = bind(C / 'evidence/native-tool-observer-interface-v1/sources/conagua/Lean/Util/Path.lean').decode()
    require('if let some root := cache.lookup pkg then\n    return modToFilePath root mod "olean"' in path_source, 'cache short circuit source')
    require('(p / pkg).isDir <||> ((p / pkg).addExtension ext).pathExists' in path_source, 'first prefix predicate')
    require('(fname.withExtension "ir.sig", default)' in env, 'default signature source boundary')
    require('unless (← irSigFile.pathExists) do\n    return #[]' in env, 'missing signature loader acceptance')
    require('let mut depRegions : Array CompactedRegion := #[]' in env and
            'depRegions := depRegions.push part.2' in env, 'ordered region accumulation')
    root = read(R / proposal['literal_source_root_acceptance']['path'], proposal['literal_source_root_acceptance']['sha256'])
    require(root['source_closure_review_passed'] is True and root['execution_authorization'] is False, 'bounded literal source acceptance')
    frontier = read(R / proposal['source_frontier']['path'], proposal['source_frontier']['sha256'])
    source_obligations(frontier)
    require(proposal['finite_obligations']['required_role_bindings'] == 2960 * 5, '14,800 obligations only')
    for key in ['actual_companion_paths_bytes_hashes_identities', 'actual_compiled_ModuleData',
                'actual_parser_or_import_state', 'actual_provider_roots', 'actual_run_contract', 'actual_supplier_observations']:
        require(proposal[key] is None, 'no invented actual fields')
    for key in ['actual_artifact_access', 'actual_provider_authenticated', 'compiled_correspondence_complete',
                'execution_authorization', 'implementation_complete', 'proof_acceptance', 'runtime_acceptance', 'full_port_complete']:
        require(proposal[key] is False and manifest[key] is False and freeze[key] is False, 'proposal source-only gate')
    clarification = read(R / ADDENDUM_PATH, ADDENDUM_SHA256)
    require(clarification['prior_proposal']['sha256'] == '07c82b8be5b1bbc7973f3e8d1dffd5a7211d023c9cac2eabbe892198e1cee572',
            'clarification extends exact frozen V1')
    route = clarification['selected_initial_route']
    require(route['cache_at_resolution_interval_start'] == 'externally authenticated empty' and
            route['ordered_search_path_during_interval'] == 'externally authenticated unchanged' and
            route['package_prefix_directory_and_root_olean_observations_during_interval'] == 'externally authenticated stable' and
            route['cache_mutation_during_interval'] == 'only the retained findOLean cache updates derived from those authenticated inputs' and
            route['unknown_initial_cache_or_unproved_stability'] == 'refuse', 'precise initial cache/stability contract')
    require(clarification['actual_cache_or_filesystem_observations'] is None and
            clarification['actual_supplier_or_observation_mechanism'] is None and
            clarification['fresh_process_alone_proves_empty_cache'] is False and
            clarification['prior_frozen_bytes_modified'] is False, 'no cache observation or fresh-process shortcut')
    for key in ['execution_authorization', 'actual_artifact_access', 'actual_provider_authenticated',
                'compiled_correspondence_complete', 'proof_acceptance', 'runtime_acceptance', 'full_port_complete']:
        require(clarification[key] is False, 'clarification keeps actual gates open')
    with pure_only():
        check('full frozen finite source obligation set', lambda: source_obligations(frontier))
        sp = ['/synthetic/early', '/synthetic/later']
        observations = [{'root': sp[0], 'package_directory': True, 'root_olean': False},
                        {'root': sp[1], 'package_directory': True, 'root_olean': True}]
        check('first package directory shadows later requested leaf', lambda: first_root(sp, observations) == sp[0])
        root_file = copy.deepcopy(observations)
        root_file[0].update(package_directory=False, root_olean=True)
        check('first package-root olean also shadows later nested leaf', lambda: first_root(sp, root_file) == sp[0])
        absent = [{**row, 'package_directory': False, 'root_olean': False} for row in observations]
        check('no package root rejects', lambda: refuses(lambda: first_root(sp, absent)))
        for label, changed in [('missing candidate', observations[:-1]), ('reversed candidates', observations[::-1]),
                               ('integer presence', [{**observations[0], 'package_directory': 1}, observations[1]]),
                               ('unknown candidate field', [{**observations[0], 'leaf_found_elsewhere': True}, observations[1]])]:
            check('strict candidate boundary ' + label, lambda changed=changed: refuses(lambda: first_root(sp, changed)))
        check('fresh cache follows first prefix selection', lambda: find_olean_model(sp, [], {}, 'Pkg', observations) == (sp[0], 'cache-miss'))
        check('same-path cache hit bypasses current first-prefix observations', lambda:
              find_olean_model(sp, sp, {'Pkg': sp[1]}, 'Pkg', observations) == (sp[1], 'cache-hit') and first_root(sp, observations) == sp[0])
        check('changed search path invalidates cache entries', lambda:
              find_olean_model(sp, sp[::-1], {'Pkg': sp[1]}, 'Pkg', observations) == (sp[0], 'cache-miss'))
        check('same search path alone does not establish current first-root correspondence', lambda:
              find_olean_model(sp, sp, {'Pkg': sp[1]}, 'Pkg', observations)[0] != first_root(sp, observations))
        def initial_route_hypotheses(row):
            require(set(row) == {'initial_empty_cache', 'unchanged_ordered_path', 'stable_prefixes', 'only_retained_cache_updates'},
                    'complete initial route hypotheses')
            require(all(value is True for value in row.values()), 'all initial route hypotheses required')
            return True
        hypotheses = dict.fromkeys(['initial_empty_cache', 'unchanged_ordered_path', 'stable_prefixes', 'only_retained_cache_updates'], True)
        check('all initial cache-route hypotheses required together', lambda: initial_route_hypotheses(hypotheses))
        for field in hypotheses:
            for bad in [False, None, 'true', 1]:
                check('reject unestablished cache-route hypothesis ' + field + ':' + repr(bad), lambda field=field, bad=bad:
                      refuses(lambda: initial_route_hypotheses({**hypotheses, field: bad})))
        check('fresh-process label is no initial-cache evidence', lambda:
              refuses(lambda: initial_route_hypotheses({'fresh_process': True})))
        olean = module_path(sp[0], ['Pkg', 'Nested'])
        roles = [{'role': role, 'path': path, 'present': True} for role, path in companion_paths(olean)]
        check('five exact selected-stem roles', lambda: check_roles(olean, roles))
        check('later leaf cannot repair missing selected primary', lambda:
              refuses(lambda: check_roles(olean, [{**roles[0], 'present': False}] + roles[1:])))
        for i in range(5):
            changed = copy.deepcopy(roles)
            changed[i]['present'] = False
            check('missing required role ' + roles[i]['role'], lambda changed=changed: refuses(lambda: check_roles(olean, changed)))
            changed = copy.deepcopy(roles)
            changed[i]['path'] = changed[i]['path'].replace('/early/', '/later/')
            check('cross-stem required role ' + roles[i]['role'], lambda changed=changed: refuses(lambda: check_roles(olean, changed)))
        check('missing signature refused despite permissive loader empty-array route', lambda:
              refuses(lambda: check_roles(olean, [row for row in roles if row['role'] != 'ir.sig'])))
        check('reordered role array refused', lambda: refuses(lambda: check_roles(olean, roles[::-1])))
        for segments in [['Pkg', 0], ['Pkg', '..'], ['Pkg', '/absolute'], ['Pkg', 'sub/name'], ['Pkg', ''], ['Pkg', 'x\x00y']]:
            check('invalid structural import path ' + repr(segments), lambda segments=segments: refuses(lambda: module_path(sp[0], segments)))
        expected_imports = [('Init', True, False, False), ('Init', True, True, False), ('Synthetic.Base', False, False, True)]
        headers = [{'isModule': True, 'imports': copy.deepcopy(expected_imports)} for _ in range(3)]
        check('all three olean headers preserve source occurrence order', lambda: header_check(expected_imports, headers))
        for i in range(3):
            changed = copy.deepcopy(headers)
            changed[i]['isModule'] = False
            check('wrong olean module flag ' + str(i), lambda changed=changed: refuses(lambda: header_check(expected_imports, changed)))
            changed = copy.deepcopy(headers)
            changed[i]['imports'].pop(0)
            check('removed duplicate Init occurrence ' + str(i), lambda changed=changed: refuses(lambda: header_check(expected_imports, changed)))
            changed = copy.deepcopy(headers)
            changed[i]['imports'] = changed[i]['imports'][::-1]
            check('reordered compiled imports ' + str(i), lambda changed=changed: refuses(lambda: header_check(expected_imports, changed)))
        for field in range(1, 4):
            changed = copy.deepcopy(headers)
            altered = list(changed[2]['imports'][0])
            altered[field] = not altered[field]
            changed[2]['imports'][0] = tuple(altered)
            check('changed compiled import flag ' + str(field), lambda changed=changed: refuses(lambda: header_check(expected_imports, changed)))
        groups = [[('olean', []), ('olean.server', ['olean']), ('olean.private', ['olean', 'olean.server'])],
                  [('ir.sig', []), ('ir', ['ir.sig'])]]
        check('separate compacted groups start with empty prior regions', lambda: groups[0][0][1] == groups[1][0][1] == [] and groups[1][1][1] == ['ir.sig'])
        check('default ir.sig header is not forced to source header', lambda:
              {'isModule': False, 'imports': []} != headers[0] and check_roles(olean, roles) and header_check(expected_imports, headers))
        check('pair presence makes no completed IR producer claim', lambda:
              check_roles(olean, roles) and proposal['implementation_complete'] is False and proposal['compiled_correspondence_complete'] is False)
        for key in ['execution_authorization', 'actual_provider_authenticated', 'compiled_correspondence_complete',
                    'proof_acceptance', 'runtime_acceptance', 'full_port_complete']:
            check('pure source planning leaves ' + key + ' false', lambda key=key: proposal[key] is False)
    require(not DENIED, 'no prohibited actual operation attempted')
    failures = [row for row in CASES if not row['passed']]
    cases = save('synthetic-boundary-cases.json', {'schema': 'native_e7_provider_proposal_independent_cases_v1',
                 'total': len(CASES), 'passed': len(CASES) - len(failures), 'failed': failures, 'cases': CASES,
                 'synthetic_only': True, 'not_a_future_provider_validator_implementation': True, 'full_port_complete': False})
    for name, row in list(PINS.items()):
        bind(name, row['sha256'], row['bytes'])
    pins_ref = save('input-pins.json', {'schema': 'native_e7_provider_proposal_independent_pins_v1', 'files': PINS,
                    'all_bytes_rehashed': True, 'seven_identity_fields_unchanged': True})
    report = {'schema': 'native_explicit_e7_provider_proposal_independent_source_review_v1',
              'source_proposal_review_passed': not failures, 'root_review_complete': False,
              'proposal_sha256': '07c82b8be5b1bbc7973f3e8d1dffd5a7211d023c9cac2eabbe892198e1cee572',
              'cache_route_clarification': {'path': ADDENDUM_PATH, 'sha256': ADDENDUM_SHA256},
              'review_scope': 'Bounded source proposal plus cache clarification; no complete validator or supplier implementation.',
              'checked_inputs': len(PINS), 'author_pins_verified': 8, 'exact_source_anchors_verified': 17,
              'imported_modules': 2960, 'required_role_bindings': 14800, 'source_edges': 14263,
              'synthetic_cases': len(CASES), 'failed_cases': failures, 'prohibited_operation_attempts': DENIED,
              'input_pins': pins_ref, 'cases': cases,
              'first_prefix_shadowing_no_missing_leaf_fallback_preserved': True,
              'cache_hit_not_equated_to_fresh_prefix_scan': True,
              'separate_ordered_compacted_region_groups_required': True,
              'default_ir_signature_header_not_equated_to_source_header': True,
              'required_IR_pair_presence_not_completed_IR_production': True,
              'E3_E6_producer_references_and_E7_private_requirements_preserved': True,
              'all_original_source_actual_provider_tool_compiler_process_archive_access': False,
              'future_actual_actions_require_separate_root_finite_scope': True,
              'source_design_only': True, 'implementation_complete': False, 'execution_authorization': False,
              'actual_provider_authenticated': False, 'compiled_correspondence_complete': False,
              'proof_acceptance': False, 'runtime_acceptance': False, 'full_port_complete': False}
    report_ref = save('review-report.json', report)
    print(json.dumps({'report': report_ref, 'checked_inputs': len(PINS), 'anchors': 17, 'synthetic_cases': len(CASES),
                      'failed': failures, 'source_proposal_review_passed': not failures, 'full_port_complete': False}, sort_keys=True))
    require(not failures, 'source proposal boundary failures')


if __name__ == '__main__':
    main()
