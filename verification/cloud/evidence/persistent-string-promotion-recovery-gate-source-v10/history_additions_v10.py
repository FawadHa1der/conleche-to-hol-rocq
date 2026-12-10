"""Source fragment for the additive V10 history adapter; not a runtime module."""
import ast
import copy
import math
import shlex

V10_FULL_COLLECTION_SCHEMA = 'promotion_generation4_preservation_actual_tool_terminal_collection_v1'
V10_FULL_OUTCOME_SCHEMA = 'promotion_generation4_preservation_outer_outcome_v1'
V10_TEMPLATE_SPECS = (
    (E+'/persistent-string-promotion-generation4-preservation-root-source-v2/command-template.json',
     'aaa1d46e24a8b9ee112bf2a58edc91d1b83d407136d3b04e31cf2466dd380eab'),
    (E+'/persistent-string-promotion-generation4-preservation-root-source-v3/command-template.json',
     '339b2864c00660091f5ec522157b3339ff09a50ee1df1d564a04d5629d371b38'),
)


def v10_full_collection_job(job):
    return job['collection_schema'] == V10_FULL_COLLECTION_SCHEMA


def v10_collection_key(value):
    value = ref(value)
    return ('exact_collection', value['path'], value['sha256'])


def v10_history_key(job):
    if job['session_id'] is None:
        need(v10_full_collection_job(job), 'null session requires exact full collection')
        return v10_collection_key(job['collection'])
    return nat(job['session_id'], 'observed actual session', True)


def v10_collection_validator(source, collection_schema, terminal_exit):
    """Only three AST predicates differ from pinned pure full11 validation.

    Raw collections are never normalized. Schema, terminal exit and stdout
    encoder are specialized; all shape/session/poll/metadata predicates remain.
    """
    need(type(source) is bytes and hashlib.sha256(source).hexdigest() == FIXED['post'][1], 'pinned pure collection validator bytes')
    need(collection_schema == V10_FULL_COLLECTION_SCHEMA, 'closed full collection schema')
    need(type(terminal_exit) is int and terminal_exit in (0, 1), 'actual terminal exit zero or one')
    parsed = ast.parse(source)
    selected_names = {'require', 'canon', 'same', 'strict_json', 'integer', 'utc', 'no_acceptance', 'validate_collection'}
    selected = [copy.deepcopy(node) for node in parsed.body if isinstance(node, ast.FunctionDef) and node.name in selected_names]
    need(len(selected) == len(selected_names) and {node.name for node in selected} == selected_names, 'exact pure validator function selection')
    function = next(node for node in selected if node.name == 'validate_collection')
    original = copy.deepcopy(function)
    schema_expr = ast.dump(ast.parse("collection['schema'] == 'hol_remaining100_completed_audit_actual_tool_terminal_collection_v1'", mode='eval').body, include_attributes=False)
    exit_expr = ast.dump(ast.parse("result['exit_code'] == 0", mode='eval').body, include_attributes=False)
    stdout_expr = ast.dump(ast.parse('canon(outcome)', mode='eval').body, include_attributes=False)
    replacements = {'schema': 0, 'exit': 0, 'stdout': 0}

    class Adapt(ast.NodeTransformer):
        def visit_Compare(self, node):
            shape = ast.dump(node, include_attributes=False)
            if shape == schema_expr:
                replacements['schema'] += 1
                return ast.copy_location(ast.parse("collection['schema'] == expected_collection_schema", mode='eval').body, node)
            if shape == exit_expr:
                replacements['exit'] += 1
                return ast.copy_location(ast.parse("result['exit_code'] == expected_terminal_exit", mode='eval').body, node)
            return self.generic_visit(node)

        def visit_Call(self, node):
            if ast.dump(node, include_attributes=False) == stdout_expr:
                replacements['stdout'] += 1
                return ast.copy_location(ast.parse('sorted_default_json(outcome)', mode='eval').body, node)
            return self.generic_visit(node)

    function = Adapt().visit(function)
    need(replacements == {'schema': 1, 'exit': 1, 'stdout': 1}, 'exact three bounded validator adaptations')
    need(ast.dump(original, include_attributes=False) != ast.dump(function, include_attributes=False), 'validator specialization required')
    selected = [function if node.name == 'validate_collection' else node for node in selected]
    module = ast.fix_missing_locations(ast.Module(body=selected, type_ignores=[]))
    namespace = {'datetime': datetime, 'hashlib': hashlib, 'json': json, 'math': math, 're': re, 'shlex': shlex,
                 'ROOT': ROOT, 'expected_collection_schema': collection_schema, 'expected_terminal_exit': terminal_exit,
                 'sorted_default_json': lambda value: json.dumps(value, sort_keys=True)}
    exec(compile(module, '<pinned-full11-validator-three-field-specialization>', 'exec', dont_inherit=True, optimize=0), namespace)
    return namespace['validate_collection']


def v10_historical_checked_map(inputs, pins, legacy, history):
    need(type(pins) is dict and bool(pins), 'finite historical checked map')
    for path, sha in pins.items():
        if path == ROOT+'/rocq/AguaLArenaPoolCopy0Loop.v' and sha == '5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f':
            provenance = legacy['v10_provenance'](inputs, history)
            retained = ref(provenance['before_source'])
            need(retained == {'path': E+'/pool-copy0-loop-conversion-repair-source-v1/before/AguaLArenaPoolCopy0Loop.v',
                              'sha256': sha}, 'exact historical Loop path and digest')
            inputs.raw(retained)
        else:
            inputs.raw({'path': path, 'sha256': sha})


def v10_template_argv(inputs, specification, legacy, history):
    path, sha = specification
    template = inputs.doc({'path': path, 'sha256': sha})
    exact(template, 'schema actual_dispatch_performed_by_template actual_tool_collection_schema argv cwd full_port_complete outer_outcome_schema proof_acceptance stdout_encoding', 'reviewed preservation argv template')
    need(template['schema'] == 'promotion_generation4_preservation_root_command_template_v1' and
         template['actual_dispatch_performed_by_template'] is False and template['cwd'] == ROOT, 'inert independently derived command template')
    flags(template)
    need(template['actual_tool_collection_schema'] == V10_FULL_COLLECTION_SCHEMA and template['outer_outcome_schema'] == V10_FULL_OUTCOME_SCHEMA,
         'closed reviewed preservation schemas')
    need(template['stdout_encoding'] == "json.dumps(outcome,sort_keys=True)+'\\n' with default separators", 'reviewed root stdout format')
    argv = list(template['argv'])
    need(type(template['argv']) is list and len(argv) == 9 and all(type(value) is str for value in argv[:-1]), 'exact nine-token reviewed argv')
    need(argv[:4] == [PYTHON, '-I', '-B', '-c'], 'reviewed isolated loader prefix')
    deferred = argv[-1] is None
    if deferred:
        need(argv[7] == CLOUD+'/persistent-string-promotion-generation4-preservation-root-source-review-v2.json', 'sole deferred root-review path')
        need(inputs.pins.get(argv[7]) == '67d4c84b6e8ae3c197cf4621c175e8f3801aad53b257e1ba706e227d5de856f3', 'exact issued V2 root review required')
        argv[-1] = '67d4c84b6e8ae3c197cf4621c175e8f3801aad53b257e1ba706e227d5de856f3'
    root_ref = ref({'path': argv[7], 'sha256': argv[8]})
    review = inputs.doc(root_ref)
    need(review['issuer'] == 'root' and review['source_review_passed'] is True and review['actual_preservation_authorized_after_fresh_serial_admission'] is True,
         'preservation source root clearance')
    flags(review, ('compiler_launch_authorized', 'proof_acceptance', 'full_port_complete'))
    need(same(review['launcher'], {'path': argv[5], 'sha256': argv[6]}), 'reviewed source launcher identity')
    need(type(review['checked_files']) is dict and bool(review['checked_files']), 'preservation root finite source map')
    need(review['checked_files'].get(argv[5]) == argv[6], 'root source map binds matched launcher')
    if deferred:
        need(review['schema'] == 'persistent_string_promotion_generation4_preservation_root_source_review_v2', 'explicit V2 minimal-delta review schema')
        peer_ref = {'path': CLOUD+'/persistent-string-promotion-generation4-preservation-independent-source-review-v2.json', 'sha256': 'd1bb6aec8f0b56deb3b13ff6bc3fdcc125d768df2fd14453b6dc6c530f815b59'}
        need(same(review['independent_review'], peer_ref), 'V2 independent delta/conservation review')
        peer = inputs.doc(peer_ref)
        need(peer['schema'] == 'persistent_string_promotion_generation4_preservation_independent_source_review_v2' and
             peer['source_review_passed'] is True and same(peer['blocking_findings'], []) and
             same(peer['launcher'], review['launcher']) and same(peer['worker'], review['worker']), 'V2 independent source bindings')
        flags(peer, ('execution_authorization', 'compiler_launch_authorized', 'proof_acceptance', 'full_port_complete'))
        v10_historical_checked_map(inputs, peer['checked_files'], legacy, history)
        predecessor = inputs.doc({'path': CLOUD+'/persistent-string-promotion-generation4-preservation-root-source-review-v1.json',
                                  'sha256': 'd4b7c20165e6aacd349117b74aeb6b19c55865164c3dc8548e72d5c314682393'})
        need(predecessor['schema'] == 'persistent_string_promotion_generation4_preservation_root_source_review_v1' and
             predecessor['issuer'] == 'root' and predecessor['source_review_passed'] is True and
             predecessor['full_worker_and_launcher_source_reviewed'] is True, 'preserved V1 full review')
        flags(predecessor, ('compiler_launch_authorized', 'proof_acceptance', 'full_port_complete'))
        v10_historical_checked_map(inputs, predecessor['checked_files'], legacy, history)
        for template_path, template_sha in V10_TEMPLATE_SPECS:
            need(review['checked_files'].get(template_path) == template_sha, 'new root review must pin both independently derived argv templates')
    else:
        need(root_ref['sha256'] == 'd4b7c20165e6aacd349117b74aeb6b19c55865164c3dc8548e72d5c314682393' and
             review['schema'] == 'persistent_string_promotion_generation4_preservation_root_source_review_v1' and
             review['full_worker_and_launcher_source_reviewed'] is True, 'exact V1 full source review')
    v10_historical_checked_map(inputs, review['checked_files'], legacy, history)
    return argv


def v10_preservation_receipt(inputs, job, outcome, argv, legacy, history):
    generation = 'v2' if argv[8] == '67d4c84b6e8ae3c197cf4621c175e8f3801aad53b257e1ba706e227d5de856f3' else 'v1'
    source_root = E+'/persistent-string-promotion-generation4-preservation-source-'+generation
    outer_root = E+'/persistent-string-promotion-generation4-preservation-actual-'+generation
    review = inputs.doc({'path': argv[7], 'sha256': argv[8]})
    recipe_path = source_root+'/launch-recipe.json'
    recipe = inputs.doc({'path': recipe_path, 'sha256': review['checked_files'][recipe_path]})
    need(recipe['schema'] == 'persistent_string_promotion_generation4_preservation_source_recipe_v1', 'reviewed preservation recipe')
    flags(recipe, ('execution_authorization', 'compiler_launch_authorized', 'proof_acceptance', 'full_port_complete'))
    need(recipe['cwd'] == ROOT and same(recipe['python'], {'path': PYTHON, 'sha256': PYTHON_SHA}), 'reviewed preservation Python/cwd')
    need(same(recipe['worker'], review['worker']), 'reviewed worker binding')
    loader = inputs.raw(recipe['loader']).decode('utf-8')
    worker_argv = [PYTHON, '-I', '-B', '-c', loader, recipe['worker']['path'], recipe['worker']['sha256']]
    need(same(recipe['worker_command_argv'], worker_argv) and same(outcome['command_argv'], worker_argv), 'exact reviewed preservation worker argv')
    need(job['actual_command_count'] == 1 and len(job['receipt_refs']) == 1, 'one actual preservation command')
    attempt = outcome['attempt']
    evidence_root = '/workspace/.proof-native/persistent-string-promotion-generation4-preservation-jobs-'+generation
    need(type(attempt) is str and str(Path(attempt)) == attempt and str(Path(attempt).parent) == evidence_root and
         re.fullmatch(r'[0-9]{8}T[0-9]{6}-[0-9a-f]{32}', Path(attempt).name) is not None, 'exact reviewed command evidence root')
    receipt_ref = ref({'path': attempt+'/receipt.json', 'sha256': outcome['receipt_sha256']})
    need(same(job['receipt_refs'], [receipt_ref]), 'history receipt is the actual returned preservation receipt')
    receipt = inputs.doc(receipt_ref)
    need(same(receipt['command'], worker_argv) and receipt['cwd'] == ROOT and
         receipt['runner_sha256'] == recipe['runner']['sha256'] == legacy['RUNNER_SHA'] and
         same(receipt['executable'], recipe['python']), 'actual preservation command/runner/executable')
    need(receipt['status'] == outcome['runner_status'] and
         outcome['status'] == ('command_passed_not_proof_accepted' if job['exit_code'] == 0 else 'preservation_failed') and
         outcome['usable_as_origin'] is False, 'actual preservation outcome/status')
    need((job['exit_code'] == 0) == (receipt['status'] == 'command_passed_not_proof_accepted'), 'outer exit is the actual runner status projection')
    policy = {'lock': '/workspace/.proof-linux/proof.lock', 'reserve_bytes': 7*2**30, 'rss_cap_bytes': 2*2**30, 'sampling_seconds': 0.1, 'timeout_seconds': 600}
    need(same(recipe['policy'], policy), 'unchanged preservation resource/lock policy')
    receipt_policy = {k:v for k,v in policy.items() if k != 'lock'}
    receipt_policy.update(admission='headroom >= RSS cap + reserve', live='headroom >= reserve; summed process-group RSS <= cap',
                          warning='sampling is not an allocation reservation or hard cgroup limit')
    need(same(receipt['policy'], receipt_policy), 'actual preservation receipt policy')
    outputs = [E+'/persistent-string-promotion-failure-v4/'+name for name in ('inventory-before.json', 'inventory-after.json', 'whole-failed-generation.tar.gz', 'archive-manifest.json')]
    need(recipe['job_evidence_root'] == evidence_root and same(recipe['expected_output_paths'], outputs) and same(receipt['expected_outputs'], outputs), 'reviewed preservation evidence/output destinations')
    if job['exit_code'] == 0:
        need(type(receipt.get('outputs')) is dict and set(receipt['outputs']) == set(outputs), 'successful preservation has all four output digests')
        provenance = legacy['v10_provenance'](inputs, history)
        manifest_ref, archive_ref = ref(provenance['manifest']), ref(provenance['archive'])
        manifest = inputs.doc(manifest_ref)
        directory = Path(manifest_ref['path']).parent
        expected_output_hashes = {
            manifest_ref['path']: manifest_ref['sha256'], archive_ref['path']: archive_ref['sha256'],
            str(directory/'inventory-before.json'): manifest['inventory_before_sha256'],
            str(directory/'inventory-after.json'): manifest['inventory_after_sha256'],
        }
        need(same(receipt['outputs'], expected_output_hashes), 'successful outputs equal independently provenanced manifest/archive/inventories')
        for path, sha in expected_output_hashes.items():
            inputs.raw(ref({'path': path, 'sha256': sha}))
    need(job['launch_start']['path'] == outer_root+'/launch-start.json', 'reviewed preservation launch-start path')
    start = inputs.doc(job['launch_start'])
    need(start['root_review_sha256'] == argv[8], 'actual launch-start selects matched root review')
    need(type(receipt['inputs']) is dict and bool(receipt['inputs']), 'actual command finite input map')
    preflight_path = outer_root+'/preflight.json'
    preflight = inputs.doc({'path': preflight_path, 'sha256': receipt['inputs'][preflight_path]})
    flags(preflight)
    need(preflight['schema'] == 'promotion_generation4_preservation_preflight_v1' and preflight['root_serial_slot_assigned'] is True and
         same(preflight['command_argv'], worker_argv) and same(preflight['policy'], policy), 'actual source-bound preservation preflight')
    expected_inputs = {}
    def merge(mapping):
        need(type(mapping) is dict, 'finite preservation input component')
        for path, sha in mapping.items():
            need(path not in expected_inputs or expected_inputs[path] == sha, 'conflicting preservation input hashes')
            expected_inputs[path] = sha
    merge(preflight['checked_inputs']); merge(recipe['exact_input_sha256'])
    merge({argv[7]: argv[8], argv[5]: argv[6], job['launch_start']['path']: job['launch_start']['sha256']})
    for path in (preflight_path, outer_root+'/group-absence.json'):
        merge({path: receipt['inputs'][path]})
    need(same(receipt['inputs'], expected_inputs), 'complete actual preservation input union')
    v10_historical_checked_map(inputs, expected_inputs, legacy, history)


def v10_collected_pair(inputs, job, legacy, history):
    need(v10_full_collection_job(job) and job['role'] == 'whole_failed_generation_preservation', 'full11 route limited to preservation jobs')
    need(job['outcome_schema'] == V10_FULL_OUTCOME_SCHEMA, 'closed full11 outcome schema')
    code = nat(job['exit_code'], 'actual preservation exit')
    need(code in (0, 1), 'closed actual preservation exit')
    collection = inputs.doc(job['collection'])
    outcome = inputs.doc(job['outcome'])
    need(collection['schema'] == job['collection_schema'] and outcome['schema'] == job['outcome_schema'], 'full11 schema bindings')
    need(same(collection['session_id'], job['session_id']), 'actual full11 session binding')
    need(type(outcome['outer_exit_code']) is int and outcome['outer_exit_code'] == code, 'actual full11 outer exit binding')
    flags(collection); flags(outcome)
    validator = v10_collection_validator(inputs.raw(fixed('post')), job['collection_schema'], code)
    matches = []
    errors = []
    for specification in V10_TEMPLATE_SPECS:
        try:
            argv = v10_template_argv(inputs, specification, legacy, history)
            validator(collection, argv, outcome)
        except (ValueError, KeyError, TypeError) as error:
            errors.append(str(error))
        else:
            matches.append((specification, argv))
    need(len(matches) == 1, 'exactly one independently reviewed full11 dispatch must match: '+repr(errors))
    v10_preservation_receipt(inputs, job, outcome, matches[0][1], legacy, history)
    need(utc(outcome['finished_utc']) <= utc(collection['recorded_utc']), 'full11 collection predates terminal')
    return collection, outcome


def v10_null_preservers(inputs, record, sids, indexed, failed_job):
    """Resolve actual null sessions only through exact reviewed collections."""
    review = inputs.doc(record['independent_review'])
    exact(review, 'schema reviewer recorded_utc failed_collection whole_generation_manifest preservation_collections checked_files whole_generation_preserved originals_unchanged usable_as_origin blocking_findings proof_acceptance full_port_complete', 'independent preservation review')
    values = review['preservation_collections']
    need(type(values) is list and len(values) == len(sids), 'exact null-preserver collection vector')
    collections, keys = [], set()
    for sid, value in zip(sids, values):
        value = ref(value)
        candidates = [item for item in indexed.values() if same(item['job']['collection'], value)]
        need(len(candidates) == 1, 'null preserver must resolve to one listed exact collection')
        item = candidates[0]; pj = item['job']; key = v10_history_key(pj)
        need(same(pj['session_id'], sid), 'preserver exact observed session vector')
        need(key not in keys, 'duplicate null-preserver collection'); keys.add(key)
        if sid is None:
            need(v10_full_collection_job(pj), 'null preserver requires full11 actual collection')
        else:
            nat(sid, 'actual preservation session', True)
        need(pj['role'] == 'whole_failed_generation_preservation' and pj['exit_code'] == 0 and
             indexed[v10_history_key(failed_job)]['collected'] <= item['began'] <= item['collected'], 'successful later actual preservation job')
        collections.append(value)
    return collections, [indexed[key]['collected'] for key in keys]
