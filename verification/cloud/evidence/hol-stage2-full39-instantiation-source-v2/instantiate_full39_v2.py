"""Pure, held G04 preparation from explicitly supplied source/metadata bytes.

This module performs no filesystem, process, compiler, observer or native read.
The external request hash authenticates a request, never its claimed current
filesystem provenance. Returned plans are not execution or proof authority.
"""
import ast
import hashlib
import json
import math
from pathlib import PurePosixPath
import re
import shlex

PINS = {
    'recipe_source': '38ac8e3c8dee3bd6a4f440d831a9df2bdfd5ac8c626238fa5a54a1fec7192a5f',
    'binder_source': '683c90c04d50e564ed7b0855d470ee28ed6993f763eab45bb251ba8fa1ede1f2',
    'clock_source': 'e6090cfa6aa60dad61bfe00f4ad33eafa486ae9ec13efa2ae669336b545fb612',
    'reader_source': 'bf6ce200691fc06b776443f1af3e4d2bb576dba86e7ccd04b8b5942a23da2c93',
    'observer_source': '59f45d85893f1a9ab38194224b92a840b089b331eefcd231954a16df6eeaeb8c',
    'helper_source': '227d46337414f04982ba5eb38e7f4d4b7f1314c011284fa33151a14e19858ac6',
    'runner_source': 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6',
    'audit_contract': '2d59cd998eb5f2449b3a5aded8e559fdf41d4bd478cfadccad82928102cae084',
    'source_plan': 'af1ace8227409969ffffe85b9dd3db4c156cdaf989937499ba21bc7e3bc240af',
    'inventory': '2d702c62a256542c92e2f44ba98e1a659f4a8d7886579a234dd45f3a77f32b01',
    'toolchain_frame': '057ea1d88db78266b2e75b0ff5e0e100036ab74c1a8c5995a1f677221863d7aa',
    'origin_root': 'ff36862d820420ef2c448b325638b73f0e8d1809bb941b702ec783c7163f4f5b',
    'origin_auditor': '4607bd38d607967f75e2d2ce08fd72ed43c871d1fe4620f36ca19e8b763d7467',
}
BOOTSTRAP = 'Native_dynamic_restore_stage2_linux_baseline'
CONTROL_PINS = {
    BOOTSTRAP: '81e682431fc73da0a180f88b12c543e7aecd9b033fb3120ada2da68d642c8b3b',
    'Native_dynamic_restore_stage2_admission': 'f566dc8bad8f2befb90a4ae1873efb3031913c9b2b791197eb8fd6fb53fa4eb4',
    'Native_dynamic_restore_stage2_server': 'e13c89160afadd94802eeedd77a73c09a333587d8bc1d2cd3758dd82c2bf4f45',
}
REVIEW_ROLES = ('clock_review', 'metadata_review', 'observer_review')
EXECUTABLE_ROLES = ('producer_executable', 'metadata_executable', 'observer_executable')
LATE_ROLES = ('metadata_context', 'metadata_catalog', 'observer_catalog')
ROLES = set(PINS) | {'origin_result', 'origin_ledger', *REVIEW_ROLES, *EXECUTABLE_ROLES, *LATE_ROLES}
REQUEST_KEYS = ('schema', 'artifacts', 'roles', 'source_members', 'control_template_members',
                'recipe_parameters', 'run_directory', 'nonce', 'roots', 'plan_path',
                'producer_evidence_directory', 'late_job_evidence')
LATE_EVIDENCE_NAMES = {'receipt': 'receipt.json', 'request': 'request.json',
    'admission': 'admission.json', 'samples': 'samples.jsonl',
    'final_memory': 'final-memory.json', 'log': 'command.log'}
ARTIFACT_KEYS = ('path', 'sha256', 'origin', 'original_path', 'kind', 'canonical_path')
KINDS = {'cmi', 'cmo', 'cma', 'bytecode', 'elf', 'ml', 'source', 'toolchain_file', 'evidence'}
CATALOG_KINDS = {'cmi', 'cmo', 'cma', 'bytecode', 'elf'}
ORIGINS = {'accepted342', 'toolchain', 'fresh36', 'source', 'native', 'evidence'}
FALSE_FLAGS = {'execution_authorized': False, 'runtime_activated': False,
               'proof_acceptance': False, 'full_port_complete': False}
CLOCK_OBSERVATIONS = [
    'same_boot_id_before_after_every_job', 'same_producer_pid_start_executable',
    'CLOCK_MONOTONIC_before_first_compile', 'serial_before_after_all_39_jobs',
    'exact_complete_terminal_receipt_hashes', 'no_hidden_generation_gaps']
OBSERVER_OBSERVATIONS = [
    'complete_before_after_file_sha256', 'complete_lstat_identity_and_readlink',
    'derived_canonical_alias_and_ancestor_closure', 'complete_recursive_directory_membership',
    'no_special_files_or_hardlinks']
METADATA_FIELDS = {'unit', 'cmi_member', 'code_member', 'self_crc', 'interface_imports',
                   'required_initializers', 'global_reads', 'provided_globals', 'primitives',
                   'primitive_exports', 'baseline_registry', 'baseline_initializer_order',
                   'code_containers', 'linkage'}
MAX_JSON = 8 * 2**20
MAX_RAW_TOTAL = 128 * 2**20


def require(value, message):
    if not value:
        raise ValueError(message)


def sha(raw):
    require(type(raw) is bytes, 'exact bytes required')
    return hashlib.sha256(raw).hexdigest()


def digest(value):
    require(type(value) is str and re.fullmatch('[0-9a-f]{64}', value), 'invalid SHA256')
    return value


def fields(value, names):
    require(type(value) is dict and set(value) == set(names), 'closed object fields differ')
    return value


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=True,
                      allow_nan=False).encode()


def strict_json(raw, maximum=MAX_JSON):
    require(type(raw) is bytes and len(raw) <= maximum, 'invalid/oversized supplied JSON')
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, 'duplicate JSON key')
            result[key] = value
        return result
    def invalid(value):
        raise ValueError('nonfinite JSON value')
    def finite(value):
        result = float(value)
        require(math.isfinite(result), 'nonfinite JSON number')
        return result
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=invalid, parse_float=finite)


def absolute(value):
    require(type(value) is str and value.isascii() and not any(ord(c) < 32 or ord(c) == 127 for c in value),
            'path must be ASCII without controls')
    path = PurePosixPath(value)
    require(path.is_absolute() and str(path) == value and '..' not in path.parts, 'noncanonical absolute syntax')
    return path


def member_name(value):
    require(type(value) is str and re.fullmatch(r'artifacts/[A-Za-z0-9_.-]+', value), 'invalid logical member')
    return value


def disjoint(left, right):
    left, right = absolute(left), absolute(right)
    return left != right and left not in right.parents and right not in left.parents


def _selected_functions(raw, pin, names, namespace):
    """Only exact pinned function definitions, never source module imports/body."""
    require(sha(raw) == pin, 'changed pinned pure source')
    tree = ast.parse(raw)
    selected = [node for node in tree.body if isinstance(node, ast.FunctionDef) and node.name in names]
    require(len(selected) == len(names) and {node.name for node in selected} == set(names), 'missing pure function')
    for node in selected:
        require(not node.decorator_list and node.returns is None and not node.args.defaults
                and not node.args.kw_defaults
                and all(arg.annotation is None for arg in (*node.args.posonlyargs, *node.args.args, *node.args.kwonlyargs)),
                'unexpected eager function expression')
        require(not any(isinstance(child, (ast.Import, ast.ImportFrom, ast.Global, ast.Nonlocal))
                        for child in ast.walk(node)), 'selected function contains operational import/state')
    namespace = dict(namespace)
    # Pinned definitions contain no annotations/decorators/default calls. The
    # selected functions are the retained pure recipe/render/shape checks only.
    exec(compile(ast.Module(body=selected, type_ignores=[]), '<pinned-pure-functions>', 'exec'), namespace)
    return namespace


def _origin_metadata(raw, roles, artifacts):
    root = strict_json(raw[roles['origin_root']])
    report = strict_json(raw[roles['origin_auditor']])
    require(root['component_replay_accepted'] is True and root['accepted_mathematical_source_prefix'] == 342
            and root['stage2_acceptance'] is False and root['full_port_complete'] is False,
            'wrong accepted Linux342 scope')
    require(root['auditor_report']['sha256'] == PINS['origin_auditor']
            and report['status'] == 'actual_remaining100_exact516_exports_and_strict_chain_verified'
            and report['full_port_complete'] is False
            and report['historical_registry446_or_stage2_acceptance'] is False, 'wrong accepted auditor')
    for key in ('result', 'ledger'):
        require(sha(raw[roles['origin_' + key]]) == digest(report[key + '_sha256']), 'accepted metadata chain differs')
    result = strict_json(raw[roles['origin_result']], MAX_RAW_TOTAL)
    # Retain and authenticate the ledger; actual mathematical projection is the
    # later binder's job. This builder neither substitutes nor normalizes it.
    strict_json(raw[roles['origin_ledger']], MAX_RAW_TOTAL)
    require(result['status'] == 'fresh_remaining100_exact516_exports_and_state_extension_passed'
            and result['ledger_sha256'] == report['ledger_sha256']
            and result['full_port_complete'] is False and result['port_proof_acceptance'] is False,
            'wrong accepted result scope')
    commands = result['commands']
    require(type(commands) is list and len(commands) == 106, 'wrong accepted106 recipe')
    links = [row for row in commands if row['label'] == 'link']
    require(len(links) == 1, 'missing/duplicate accepted link')
    argv = links[0]['command']
    start = argv.index('zarith.cma') + 1
    old_objects = argv[start:-2]
    require(argv[start - 2:start] == ['unix.cma', 'zarith.cma'] and argv[-2] == '-o'
            and old_objects and len(old_objects) == len(set(old_objects)), 'changed accepted link split')
    require(type(result['inputs']) is dict, 'missing accepted input hashes')
    current = {}
    for row in artifacts.values():
        if row['origin'] == 'accepted342':
            require(result['inputs'].get(row['original_path']) == row['sha256'], 'unbound accepted artifact origin')
    for original in old_objects:
        require(absolute(original).suffix == '.cmo', 'accepted prior link is not ordinary CMO')
        matches = [row for row in artifacts.values() if row['origin'] == 'accepted342'
                   and row['original_path'] == original]
        require(len(matches) == 1, 'missing/ambiguous current prior object')
        require(matches[0]['kind'] == 'cmo', 'accepted prior link object must be classified CMO')
        current[original] = matches[0]['path']
    copied = [dict(row) for row in commands]
    for row in copied:
        if row['label'] == 'link':
            row['command'] = [current.get(arg, arg) for arg in row['command']]
    return copied, current, result


def _recipe_code_members(parameters, recipe, artifacts, accepted_result, original_parser):
    """Fail fast on supplied code-name/kind/origin layout, never physical shadows.

    The actual reader/observer must still capture complete directory membership
    and inspect real code bytes; this pure check uses only the supplied names.
    """
    bypath = {row['path']: (member, row) for member, row in artifacts.items()}
    def select(path, kind, origin):
        require(path in bypath, 'missing required recipe code artifact')
        member, row = bypath[path]
        require(row['kind'] == kind and row['origin'] == origin,
                'required recipe code kind/origin differs')
        digest(row['sha256'])
        return member
    stdlib = parameters['stdlib']
    standard = [select(stdlib + '/stdlib.cma', 'cma', 'toolchain'),
                select(stdlib + '/std_exit.cmo', 'cmo', 'toolchain')]
    dynlink = select(parameters['dynlink_archive'], 'cma', 'toolchain')
    argv = recipe['compile_and_link'][-1]['command']
    directories = list(dict.fromkeys([parameters['build'],
        *[argv[index + 1] for index, value in enumerate(argv[:-1]) if value == '-I'], stdlib]))
    archives = {}
    for name in ('unix.cma', 'zarith.cma'):
        candidates = [str(absolute(directory) / name) for directory in directories
                      if str(absolute(directory) / name) in bypath]
        require(candidates, 'unresolved recipe archive in supplied complete artifact names')
        archives[name] = select(candidates[0], 'cma', 'toolchain')
    preprocessor_directories = list(dict.fromkeys([parameters['build'], parameters['package_dirs']['camlp5'], parameters['core']]))
    preprocessor = {}
    for name in ('pa_lexer.cmo', 'pa_extend.cmo', 'q_MLast.cmo', 'pa_j.cmo'):
        candidates = [str(absolute(directory) / name) for directory in preprocessor_directories
                      if str(absolute(directory) / name) in bypath]
        require(len(candidates) == 1, 'unresolved/shadowed supplied preprocessor object')
        origin = 'accepted342' if name == 'pa_j.cmo' else 'toolchain'
        preprocessor[name] = select(candidates[0], 'cmo', origin)
    parser = artifacts[preprocessor['pa_j.cmo']]
    require(parser['path'] == parameters['core'] + '/pa_j.cmo'
            and parser['original_path'] == original_parser
            and parser['sha256'] == accepted_result['inputs'][original_parser],
            'current HOL parser differs from accepted actual parser origin')
    return {'implicit_standard_inputs': standard, 'dynlink_archive': dynlink,
            'explicit_archive_inputs': archives, 'direct_preprocessor_inputs': preprocessor,
            'actual_directory_membership_verified': False}


def _frame_metadata(raw, roles, artifacts, prefix):
    frame = strict_json(raw[roles['toolchain_frame']])
    require(type(frame['files']) is dict and frame['files'], 'missing complete toolchain frame')
    selected = {}
    for member, row in artifacts.items():
        if row['origin'] == 'toolchain':
            require(absolute(prefix) in absolute(row['path']).parents, 'toolchain artifact outside exact prefix')
            relative = str(absolute(row['path']).relative_to(absolute(prefix)))
            selected[relative] = row
    require(set(selected) == set(frame['files']), 'not complete retained toolchain membership')
    for relative, expected in frame['files'].items():
        row = selected[relative]
        require(row['sha256'] == expected['sha256'] and
                row['canonical_path'] == str(absolute(prefix) / expected['canonical_relative']),
                'toolchain hash/canonical alias differs from retained frame')
    return frame


def _review(raw, role, source_member, source_sha, command):
    if role == 'clock_review':
        document = fields(strict_json(raw), ('schema', 'producer_source_member', 'producer_source_sha256',
            'producer_executable_member', 'required_observations', 'source_review_passed',
            'execution_authorized', 'proof_acceptance', 'full_port_complete'))
        require(document['schema'] == 'hol_stage2_generation_clock_source_review_v1'
                and document['producer_source_member'] == source_member
                and document['producer_source_sha256'] == source_sha
                and document['producer_executable_member'] == command
                and document['required_observations'] == CLOCK_OBSERVATIONS, 'clock review differs from exact selection')
    else:
        extra = 'complete_fields' if role == 'metadata_review' else 'required_observations'
        document = fields(strict_json(raw), ('schema', 'reader_source_member', 'reader_source_sha256',
            'reader_command', extra, 'source_review_passed', 'execution_authorized', 'proof_acceptance',
            'full_port_complete'))
        schema = 'hol_stage2_metadata_reader_source_review_v1' if role == 'metadata_review' else 'hol_stage2_artifact_observer_source_review_v1'
        require(document['schema'] == schema and document['reader_source_member'] == source_member
                and document['reader_source_sha256'] == source_sha and document['reader_command'] == command,
                'reader review differs from exact selection')
        if role == 'metadata_review':
            require(type(document[extra]) is list and len(document[extra]) == len(METADATA_FIELDS)
                    and set(document[extra]) == METADATA_FIELDS, 'metadata extraction review incomplete')
        else:
            require(document[extra] == OBSERVER_OBSERVATIONS, 'observer review incomplete')
    require(document['source_review_passed'] is True and all(document[key] is False
            for key in ('execution_authorized', 'proof_acceptance', 'full_port_complete')),
            'missing externally supplied source-only review')
    return document


def _aliases(artifacts, initial):
    bypath = {row['path']: row for row in artifacts.values()}
    canonical_inputs = {}
    for path, pin in initial.items():
        row = bypath[path]
        target = row['canonical_path']
        require(target in initial and initial[target] == pin, 'canonical target absent from initial hash closure')
        target_row = bypath[target]
        require(target_row['canonical_path'] == target and target_row['kind'] == row['kind'],
                'canonical target is unresolved or kind differs')
        require(canonical_inputs.get(target, pin) == pin, 'alias hash conflict')
        canonical_inputs[target] = pin
    return canonical_inputs


def instantiate(request_raw, expected_request_sha256, raw_by_member):
    """Return bytes and a held binding projection, without reading or staging.

    The caller separately anchors exact request bytes. Native artifact bytes are
    prohibited from raw_by_member; their external hash/alias records are retained
    as assertions that the real clock and binder must independently reobserve.
    """
    require(sha(request_raw) == digest(expected_request_sha256), 'external request pin differs')
    request = fields(strict_json(request_raw), REQUEST_KEYS)
    require(request['schema'] == 'hol_stage2_full39_instantiation_request_v2', 'wrong instantiation schema')
    artifacts = request['artifacts']
    roles = fields(request['roles'], ROLES)
    require(type(artifacts) is dict and 0 < len(artifacts) <= 50000, 'invalid finite artifact closure')
    bypath = {}
    for member, row in artifacts.items():
        member_name(member); fields(row, ARTIFACT_KEYS)
        absolute(row['path']); absolute(row['canonical_path'])
        require(row['path'] not in bypath and row['kind'] in KINDS and row['origin'] in ORIGINS,
                'duplicate path or unknown artifact classification')
        if row['sha256'] is not None:
            digest(row['sha256'])
        if row['origin'] == 'accepted342':
            absolute(row['original_path'])
        else:
            require(row['original_path'] is None, 'nonaccepted artifact claims prior origin')
        bypath[row['path']] = row
    require(all(member in artifacts for member in roles.values()), 'required role outside closure')
    late_rows = request['late_job_evidence']
    require(type(late_rows) is list and len(late_rows) == 38, 'exact38 late job evidence maps required')
    late_members = set()
    for late_row in late_rows:
        fields(late_row, LATE_EVIDENCE_NAMES)
        for member in late_row.values():
            member_name(member)
            require(member in artifacts and member not in late_members, 'missing/duplicate late evidence member')
            row = artifacts[member]
            require(row['kind'] == row['origin'] == 'evidence' and row['sha256'] is None
                    and row['canonical_path'] == row['path'], 'late evidence is preseeded, aliased or provider-kind')
            late_members.add(member)
    require(len(late_members) == 228 and not late_members & set(roles.values()), 'late evidence role collision')
    late_paths = {artifacts[member]['path'] for member in late_members}
    nonexec_roles = {key: value for key, value in roles.items() if key not in EXECUTABLE_ROLES}
    require(len(set(nonexec_roles.values())) == len(nonexec_roles), 'distinct contract/source/review roles collide')
    require(not set(nonexec_roles.values()) & {roles[key] for key in EXECUTABLE_ROLES}, 'executable/source role collision')
    parameters = fields(request['recipe_parameters'], ('build', 'prefix', 'core', 'stdlib',
        'package_dirs', 'ancestor_builds', 'dynlink_archive'))
    for key in ('build', 'prefix', 'core', 'stdlib', 'dynlink_archive'):
        absolute(parameters[key])
    fields(parameters['package_dirs'], ('zarith', 'camlp5'))
    for path in parameters['package_dirs'].values():
        absolute(path)
    require(type(parameters['ancestor_builds']) is list and parameters['ancestor_builds']
            and len(parameters['ancestor_builds']) == len(set(parameters['ancestor_builds'])), 'invalid ancestor search order')
    for path in parameters['ancestor_builds']:
        absolute(path)
    build, prefix, stdlib = parameters['build'], parameters['prefix'], parameters['stdlib']
    require(stdlib == prefix + '/lib/ocaml', 'selected stdlib differs from fixed environment')
    absolute(request['run_directory']); digest(request['nonce'])
    absolute(request['plan_path']); absolute(request['producer_evidence_directory'])
    roots = request['roots']
    require(type(roots) is list and 0 < len(roots) <= 256 and roots == sorted(set(roots)), 'invalid complete roots')
    for root in roots:
        require(absolute(root) != PurePosixPath('/'), 'unbounded root')
        require(disjoint(root, request['producer_evidence_directory']), 'producer evidence overlaps artifact roots')
        require(absolute(root) not in absolute(request['plan_path']).parents and root != request['plan_path'],
                'externally pinned plan must be outside artifact inventory roots')
    require(disjoint(request['plan_path'], request['producer_evidence_directory']), 'plan overlaps producer output')
    require(request['plan_path'] not in bypath, 'clock plan must not self-hash in artifacts')
    require(all(any(absolute(root) in absolute(path).parents for root in roots) for path in bypath),
            'artifact outside bounded inventory roots')
    sources = request['source_members']; templates = fields(request['control_template_members'], CONTROL_PINS)
    require(type(sources) is dict and all(member in artifacts for member in sources.values()), 'invalid source members')
    require(all(member in artifacts for member in templates.values()), 'template outside closure')
    require(len(set(sources.values())) == len(sources) and len(set(templates.values())) == 3
            and not set(sources.values()) & set(templates.values()), 'source/template member collision')
    required_raw = {roles[key] for key in PINS} | {roles['origin_result'], roles['origin_ledger']}
    required_raw |= {roles[key] for key in REVIEW_ROLES} | set(templates.values())
    required_raw |= {member for unit, member in sources.items() if unit not in CONTROL_PINS}
    require(type(raw_by_member) is dict and set(raw_by_member) == required_raw, 'missing/extra supplied source/metadata bytes')
    require(all(type(raw) is bytes for raw in raw_by_member.values())
            and sum(map(len, raw_by_member.values())) <= MAX_RAW_TOTAL, 'oversized supplied source corpus')
    for member, raw in raw_by_member.items():
        require(artifacts[member]['kind'] in ('source', 'ml', 'evidence'), 'native payload bytes not accepted')
        require(sha(raw) == artifacts[member]['sha256'], 'source/metadata bytes differ from external closure pin')
    for key, pin in PINS.items():
        require(sha(raw_by_member[roles[key]]) == pin, 'changed fixed ' + key)
    for key in PINS:
        expected_kind = 'ml' if key == 'helper_source' else 'source' if key.endswith('_source') else 'evidence'
        require(artifacts[roles[key]]['kind'] == expected_kind, 'wrong fixed source/metadata kind')
    for key in (*REVIEW_ROLES, 'origin_result', 'origin_ledger'):
        require(artifacts[roles[key]]['kind'] == 'evidence', 'review/origin metadata kind differs')
    plan = strict_json(raw_by_member[roles['source_plan']])
    audit = strict_json(raw_by_member[roles['audit_contract']])
    inventory = strict_json(raw_by_member[roles['inventory']])
    units = audit['exact_load_order']
    require(type(units) is list and len(units) == len(set(units)) == 35
            and [row['unit'] for row in plan['load_rows']] == units, 'changed exact35 order')
    require(set(sources) == {BOOTSTRAP, *units}, 'missing/extra staged36 sources')
    require([row['unit'] for row in inventory['loads']] == units, 'inventory order differs')
    for unit, member in sources.items():
        row = artifacts[member]
        require(row['path'] == build + '/' + unit.lower() + '.ml' and row['canonical_path'] == row['path']
                and row['kind'] == 'ml' and row['origin'] == 'source', 'staged source path/kind/origin differs')
        if unit not in CONTROL_PINS:
            expected = next(item['preserved_source_sha256'] for item in plan['load_rows'] if item['unit'] == unit)
            require(row['sha256'] == expected, 'changed one of preserved33 source bytes')
        else:
            require(row['sha256'] is None, 'derived control cannot be preseeded')
    for unit, member in templates.items():
        require(artifacts[member]['kind'] == 'source' and sha(raw_by_member[member]) == CONTROL_PINS[unit],
                'changed exact controls-v4 template')
    prior_commands, current_objects, accepted_result = _origin_metadata(raw_by_member, roles, artifacts)
    _frame_metadata(raw_by_member, roles, artifacts, prefix)
    pure = _selected_functions(raw_by_member[roles['recipe_source']], PINS['recipe_source'],
        {'require', 'absolute', 'recipe', 'ocaml_string'}, {'PurePosixPath': PurePosixPath, 'shlex': shlex, 'BOOTSTRAP': BOOTSTRAP})
    environment = {'PATH': prefix + '/bin:/usr/bin:/bin', 'OCAMLLIB': stdlib, 'OCAMLPATH': prefix + '/lib',
        'CAML_LD_LIBRARY_PATH': prefix + '/lib/stublibs', 'HOLLIGHT_DIR': parameters['core'],
        'HOME': build + '/runtime-home', 'TMPDIR': build + '/runtime-tmp', 'LANG': 'C', 'LC_ALL': 'C', 'TZ': 'UTC'}
    recipe = pure['recipe'](plan, prior_commands, environment, **parameters)
    original_parser = _selected_functions(raw_by_member[roles['binder_source']], PINS['binder_source'],
        {'accepted_parser_origin'}, {'require': require, 'absolute': absolute, 'digest': digest,
        'shlex': shlex})['accepted_parser_origin'](accepted_result)
    code_members = _recipe_code_members(parameters, recipe, artifacts, accepted_result, original_parser)
    render = _selected_functions(raw_by_member[roles['binder_source']], PINS['binder_source'],
        {'render_late_controls'}, {'require': require, 'absolute': absolute, 'digest': digest, 'sha': sha,
        'CONTROL_PINS': CONTROL_PINS, 'ocaml_string': pure['ocaml_string']})['render_late_controls']
    controls = render({unit: raw_by_member[member] for unit, member in templates.items()},
                      request['run_directory'], request['nonce'], recipe['dynamic_load_object_order'], units)
    derived = {sources[unit]: raw for unit, raw in controls.items()}
    fresh = {path for job in recipe['compile_and_link'] for path in job['outputs']}
    require(len(fresh) == 73 and fresh <= set(bypath), 'missing exact73 fresh output paths')
    for path in fresh:
        row = bypath[path]
        kind = 'bytecode' if path.endswith('/stage2-baseline.byte') else absolute(path).suffix[1:]
        require(row['sha256'] is None and row['kind'] == kind and row['origin'] == 'fresh36'
                and row['canonical_path'] == path, 'fresh output preseeded or misclassified')
    catalogs = {artifacts[roles[key]]['path'] for key in ('metadata_catalog', 'observer_catalog')}
    context_path = str(absolute(artifacts[roles['reader_source']]['path']).with_name('metadata-context.json'))
    require(artifacts[roles['metadata_context']]['path'] == context_path, 'context is not fixed reader sibling')
    for key in LATE_ROLES:
        row = artifacts[roles[key]]
        require(row['kind'] == row['origin'] == 'evidence' and row['sha256'] is None
                and row['canonical_path'] == row['path'], 'derived evidence is preseeded or aliased')
    null_members = set(derived) | {roles[key] for key in LATE_ROLES} | late_members | {member for member, row in artifacts.items() if row['path'] in fresh}
    require({member for member, row in artifacts.items() if row['sha256'] is None} == null_members,
            'unclassified missing input/output hash')
    require(not set(sources.values()) & {roles[key] for key in LATE_ROLES}, 'generated role collision')
    for key in (*EXECUTABLE_ROLES, 'clock_source', 'reader_source', 'observer_source', 'helper_source', *REVIEW_ROLES):
        row = artifacts[roles[key]]
        require(row['canonical_path'] == row['path'], 'source/review/command ingress must be canonical')
        if key in EXECUTABLE_ROLES:
            require(row['kind'] == 'elf' and row['origin'] in ('native', 'toolchain'), 'unbound native Python executable')
    def selected(key):
        row = artifacts[roles[key]]
        return {'path': row['path'], 'sha256': row['sha256']}
    def reader_job(label, executable, source, catalog):
        command = [selected(executable)['path'], '-I', '-B', selected(source)['path'], '--catalog', selected(catalog)['path']]
        return {'label': label, 'command': command, 'cwd': build, 'outputs': [], 'seconds': 30,
                'executable': selected(executable)}
    metadata_job = reader_job('metadata', 'metadata_executable', 'reader_source', 'metadata_catalog')
    observer_job = reader_job('observer', 'observer_executable', 'observer_source', 'observer_catalog')
    _review(raw_by_member[roles['metadata_review']], 'metadata_review', roles['reader_source'],
            PINS['reader_source'], metadata_job['command'])
    _review(raw_by_member[roles['observer_review']], 'observer_review', roles['observer_source'],
            PINS['observer_source'], observer_job['command'])
    _review(raw_by_member[roles['clock_review']], 'clock_review', roles['clock_source'],
            PINS['clock_source'], roles['producer_executable'])
    helper_paths = {'runtime': prefix + '/bin/ocamlrun', 'toplevel': prefix + '/bin/ocaml',
        'archive': stdlib + '/compiler-libs/ocamlcommon.cma', 'source': selected('helper_source')['path'],
        'include_directory': stdlib + '/compiler-libs', 'environment': environment}
    for key, kind in (('runtime', 'elf'), ('toplevel', 'toolchain_file'), ('archive', 'cma')):
        path = helper_paths[key]
        require(path in bypath and bypath[path]['kind'] == kind and bypath[path]['origin'] == 'toolchain',
                'wrong fixed helper toolchain role')
    require(bypath[helper_paths['runtime']]['canonical_path'] == helper_paths['runtime'], 'runtime must select canonical ELF')
    admitted = {build, stdlib, helper_paths['include_directory'], parameters['core'], parameters['package_dirs']['camlp5']}
    for job in recipe['compile_and_link']:
        admitted.update(job['command'][i + 1] for i, arg in enumerate(job['command'][:-1]) if arg == '-I')
    require(admitted <= set(roots), 'complete admitted search root absent')
    for row in artifacts.values():
        path = absolute(row['path'])
        if str(path.parent) in admitted and path.suffix == '.cmi':
            require(row['kind'] == 'cmi', 'admitted immediate interface left uninspected')
    for member, raw in derived.items():
        artifacts[member]['sha256'] = sha(raw)
    initial = {row['path']: row['sha256'] for member, row in artifacts.items()
               if row['path'] not in fresh | catalogs | late_paths | {context_path}}
    require(all(type(pin) is str for pin in initial.values()), 'unbound initial input')
    require(all(row['origin'] != 'fresh36' for row in artifacts.values() if row['path'] in initial),
            'fresh result claimed before compile1')
    require(all(row['kind'] != 'bytecode' for row in artifacts.values() if row['path'] in initial),
            'extra baseline bytecode; use toolchain_file for the selected toplevel')
    context = {'schema': 'hol_stage2_metadata_context_v2', 'reader_source_member': roles['reader_source'],
        'reader_source_path': selected('reader_source')['path'], 'reader_source_sha256': PINS['reader_source'],
        'reader_review': selected('metadata_review'),
        'auxiliary_inputs': {path: {'sha256': pin, 'kind': bypath[path]['kind']} for path, pin in initial.items()},
        'origins': {member: row['origin'] for member, row in artifacts.items() if row['kind'] in CATALOG_KINDS},
        'cwd': build, 'stdlib': stdlib, 'helper': helper_paths}
    context_raw = canonical(context)
    require(len(context_raw) <= MAX_JSON, 'metadata context exceeds fixed reader bound')
    derived[roles['metadata_context']] = context_raw
    artifacts[roles['metadata_context']]['sha256'] = sha(context_raw)
    initial[context_path] = sha(context_raw)
    canonical_inputs = _aliases(artifacts, initial)
    source_pins = {path: pin for path, pin in initial.items() if bypath[path]['kind'] in ('source', 'ml', 'evidence')}
    for name, pin in {**plan['helpers'], **plan['supervisor_source_pins']}.items():
        matches = [path for path, value in source_pins.items() if absolute(path).name == PurePosixPath(name).name and value == pin]
        require(len(matches) == 1, 'missing/ambiguous immutable helper/supervisor source pin')
    jobs = []
    for job in recipe['compile_and_link']:
        path = job['command'][0]
        require(path in initial and bypath[path]['canonical_path'] == path and bypath[path]['kind'] == 'elf',
                'exact environment wrapper must be initial canonical ELF')
        require(job['underlying_executable'] in initial, 'selected compiler missing before compile1')
        jobs.append({'label': job['label'], 'command': job['command'], 'cwd': build, 'outputs': job['outputs'],
                     'seconds': job['seconds'], 'executable': {'path': path, 'sha256': initial[path]}})
    jobs += [metadata_job, observer_job]
    clock_plan = {'schema': 'hol_stage2_generation_clock_plan_v2', 'runner': selected('runner_source'),
        'binder': selected('binder_source'), 'audit_contract': selected('audit_contract'), 'source': selected('clock_source'),
        'source_review': selected('clock_review'), 'executable': selected('producer_executable'),
        'artifacts': {member: {'path': row['path'], 'kind': row['kind']} for member, row in artifacts.items()},
        'initial_inputs': initial, 'jobs': jobs, 'roots': roots,
        'metadata_catalog': selected('metadata_catalog')['path'], 'observer_catalog': selected('observer_catalog')['path'],
        'late_job_evidence': late_rows}
    clock_raw = canonical(clock_plan)
    require(len(clock_raw) <= MAX_JSON, 'clock plan exceeds unchanged bound')
    clock = _selected_functions(raw_by_member[roles['clock_source']], PINS['clock_source'],
        {'require', 'sha', 'digest', 'canonical', 'strict_json', 'fields', 'path_text', 'validate_plan',
         'validate_review', 'validate_contract_plan', 'validate_late_evidence_layout'},
        {'hashlib': hashlib, 'json': json, 'math': math, 're': re, 'PurePosixPath': PurePosixPath, 'MAX_JSON': MAX_JSON,
         'RUNNER_SHA': PINS['runner_source'], 'BINDER_SHA': PINS['binder_source'], 'CONTRACT_SHA': PINS['audit_contract'],
         'OBSERVER_SHA': PINS['observer_source'], 'LATE_EVIDENCE_NAMES': LATE_EVIDENCE_NAMES,
         'FALSE_FLAGS': {key: False for key in
             ('execution_authorized', 'proof_acceptance', 'full_port_complete')}, 'REQUIRED_OBSERVATIONS': CLOCK_OBSERVATIONS})
    clock['validate_plan'](clock_raw)
    clock['validate_review'](raw_by_member[roles['clock_review']], clock_plan)
    clock['validate_contract_plan'](raw_by_member[roles['audit_contract']], clock_plan)
    prepared = {artifacts[member]['path']: raw for member, raw in {**raw_by_member, **derived}.items()}
    projected_artifacts = {member: {key: row[key] for key in ('path', 'sha256', 'origin', 'original_path', 'kind')}
                           for member, row in artifacts.items()}
    required_directories = sorted({build, build + '/runtime-home', build + '/runtime-tmp', *roots,
        str(absolute(request['plan_path']).parent), str(absolute(request['producer_evidence_directory']).parent),
        *(str(absolute(path).parent) for path in prepared),
        *(str(absolute(path).parent) for path in fresh | catalogs | late_paths)})
    require(request['producer_evidence_directory'] not in required_directories,
            'producer output itself must remain absent until producer creates it')
    projection = {'schema': 'hol_stage2_full39_held_binding_inputs_v2', 'artifacts': projected_artifacts,
        'source_members': sources, 'control_template_members': templates, 'recipe_parameters': parameters,
        'inventory_member': roles['inventory'], 'audit_contract_member': roles['audit_contract'],
        'source_plan_member': roles['source_plan'], 'toolchain_frame_member': roles['toolchain_frame'],
        'metadata_source_review_member': roles['metadata_review'], 'observation_source_review_member': roles['observer_review'],
        'generation_clock_source_review_member': roles['clock_review'], 'initial_inputs': initial,
        'compile_receipts': late_rows[:37], 'metadata_execution': late_rows[37],
        'observation_execution': {key: 'observation-job/' + name for key, name in LATE_EVIDENCE_NAMES.items()},
        'source_pins': source_pins, 'cwd': build, 'run_directory': request['run_directory'], 'nonce': request['nonce'],
        'object_paths': recipe['dynamic_load_object_order'], 'environment': environment,
        'command': [helper_paths['runtime'], build + '/stage2-baseline.byte'],
        'metadata_expected_command': {key: value for key, value in metadata_job.items() if key != 'label'},
        'observation_expected_command': {key: value for key, value in observer_job.items() if key != 'label'},
        'current_prior_object_paths': current_objects, 'recipe': recipe,
        'recipe_code_members': code_members, **FALSE_FLAGS}
    return {'schema': 'hol_stage2_full39_held_instantiation_v2', 'request_sha256': expected_request_sha256,
        'prepared_bytes': prepared, 'clock_plan_bytes': clock_raw, 'clock_plan_sha256': sha(clock_raw),
        'clock_plan_path': request['plan_path'], 'producer_evidence_directory': request['producer_evidence_directory'],
        'metadata_context_bytes': context_raw, 'metadata_context_sha256': sha(context_raw),
        'binding_inputs': projection, 'canonical_initial_inputs': canonical_inputs,
        'retained_canonical_paths': {row['path']: row['canonical_path'] for row in artifacts.values()},
        'required_directory_paths': required_directories,
        'must_be_absent_paths_before_generation': sorted(fresh | catalogs | late_paths | {request['producer_evidence_directory']}),
        'actual_anchors': dict.fromkeys(('current_native_closure', 'compile_receipts', 'provider_metadata',
            'actual_observations', 'generation_clock', 'actual_outer_terminal', 'runtime_receipt', 'independent_result_review')),
        'late_evidence_partition_bound': True, 'actual_binding_accepted': False,
        'source_instantiation_only': True, 'actual_artifact_provenance_verified': False, **FALSE_FLAGS}
