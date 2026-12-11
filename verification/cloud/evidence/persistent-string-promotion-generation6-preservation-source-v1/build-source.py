"""Authenticate retained JSON metadata and emit inert generation6 sources only.

No native path, command-input map, object, archive, process or runtime is read.
The worker and root launcher are transformed as strings, never imported.
"""
import ast
import collections
import hashlib
import json
import re
from pathlib import Path

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
E = C / 'evidence'
H = E / 'persistent-string-promotion-generation6-preservation-source-v1'
RH = E / 'persistent-string-promotion-generation6-preservation-root-source-v1'
OLD = E / 'persistent-string-promotion-generation5-preservation-source-v1'
OLD_ROOT = E / 'persistent-string-promotion-generation5-preservation-root-source-v1'
B = Path('/workspace/.proof-native/linux-persistent-string-promotion-v6')
OUTER = E / 'persistent-string-promotion-actual-launch-v6'
metadata_read = {}
pins = {}


def need(value, message):
    if not value:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def enc(value):
    return (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + '\n').encode()


def raw(ref):
    need(type(ref) is dict and set(ref) >= {'path', 'sha256'}, 'concrete metadata descriptor required')
    p = Path(ref['path'])
    need(p.is_absolute() and str(p) == ref['path'] and '..' not in p.parts and p.is_relative_to(C),
         'source author may only read repository source or retained metadata')
    data = p.read_bytes()
    need(len(data) <= 16 * 1024**2 and sha(data) == ref['sha256'], 'bounded authenticated metadata ' + str(p))
    if 'bytes' in ref:
        need(len(data) == ref['bytes'], 'retained metadata byte length')
    metadata_read[str(p)] = ref['sha256']
    return data


def doc(ref):
    return json.loads(raw(ref))


def ref(path, digest):
    return {'path': str(path), 'sha256': digest}


def merge(path, digest):
    path = str(path)
    need(Path(path).is_absolute() and '..' not in Path(path).parts and type(digest) is str
         and len(digest) == 64 and all(c in '0123456789abcdef' for c in digest), 'exact declared input')
    need(path not in pins or pins[path] == digest, 'conflicting declared input: ' + path)
    pins[path] = digest


def union(target, path, digest):
    need(path not in target or target[path] == digest, 'conflicting receipt declaration')
    target[path] = digest


def put(path, data):
    with path.open('xb') as stream:
        stream.write(data)
    return ref(path, sha(data))


def save(path, value):
    return put(path, enc(value))


def main():
    parameters_path = H / 'PARAMETERS.resolved.json'
    parameters_bytes = parameters_path.read_bytes()
    parameters = json.loads(parameters_bytes)
    metadata_read[str(parameters_path)] = sha(parameters_bytes)
    need(parameters['source_only'] is True and parameters['ready'] is False
         and parameters['execution_authorization'] is False and parameters['proof_acceptance'] is False
         and parameters['full_port_complete'] is False, 'inert concrete source parameters')
    root_ref = parameters['root_failure_disposition']
    root = doc(root_ref)
    peer = doc(parameters['failure_peer_results'])
    markers = doc(peer['marker_copy_metadata'])
    receipts_meta = doc(peer['receipt_metadata'])
    census_meta = doc(peer['generation_stat_census'])
    history_meta = doc(peer['history_control_metadata'])
    need(root['schema'] == 'persistent_string_promotion_v6_failure_root_metadata_disposition_v1'
         and root['issuer'] == 'root' and root['actual_tool_session'] == 70628
         and root['actual_tool_terminal_exit_code'] == 1 and root['command_receipt_count'] == 115,
         'exact root failed generation')
    need(root['actual_tool_terminal_collected'] is True
         and root['exact_reviewed_guard_dispatch_and_all_actual_returns_verified'] is True,
         'root must authenticate complete actual terminal')
    for key in ('proof_acceptance', 'full_port_complete', 'kernel_audit_performed',
                'whole_failed_generation_archived', 'failed_generation_reusable_or_accepted'):
        need(root[key] is False, 'failure metadata cannot imply preservation or proof')
    need(peer['actual_tool_session'] == 70628 and peer['failure_accountability_review_passed'] is True
         and peer['blocking_findings'] == [] and peer['failure_exit_code'] == -15,
         'exact independent failure metadata')
    for path, digest in root['checked_files'].items():
        merge(path, digest)
    for original, retained in root['retained_copies'].items():
        need(root['checked_files'][original] == retained['sha256'], 'root retained-original digest')
        merge(original, retained['sha256']); merge(retained['path'], retained['sha256'])
    merge(root_ref['path'], root_ref['sha256'])
    merge(parameters['failure_peer_results']['path'], parameters['failure_peer_results']['sha256'])
    for key in ('marker_copy_metadata', 'receipt_metadata', 'generation_stat_census', 'history_control_metadata'):
        merge(peer[key]['path'], peer[key]['sha256'])

    def retained(original):
        descriptor = root['retained_copies'][str(original)]
        need(peer['retained_copies'][str(original)]['sha256'] == descriptor['sha256'], 'root/peer retained metadata agree')
        return doc(descriptor)

    result = retained(B / 'partial-extension-result.json')
    need(result['status'] == 'not_passed' and len(result['commands']) == 115
         and peer['failed_result'] == parameters['failed_result_declared'], 'exact failed result')
    observed_receipts, input_union, raw_union, receipt_union, leaders = [], {}, {}, {}, []
    need(len(receipts_meta['rows']) == 115, 'all current receipt metadata rows')
    for item, declared in zip(result['commands'], receipts_meta['rows']):
        original = item['receipt']; digest = item['receipt_sha256']
        need(declared['receipt'] == ref(original, digest) and declared['label'] == item['label'], 'receipt sequence')
        receipt = retained(original)
        need(declared['retained_receipt']['sha256'] == digest, 'retained receipt identity')
        need(declared['inputs'] == receipt['inputs'] and declared['leader'] == receipt['leader']
             and declared['status'] == receipt['status'] and declared['exit_code'] == receipt['exit_code'],
             'parsed retained receipt metadata')
        observed_receipts.append(receipt); leaders.append(receipt['leader']); union(receipt_union, original, digest)
        for path, value in receipt['inputs'].items():
            union(input_union, path, value)
        row_raw = {}
        for name, value in receipt['evidence_files'].items():
            need(Path(name).name == name and name not in ('.', '..'), 'raw evidence basename')
            path = str(Path(original).parent / name); union(raw_union, path, value); row_raw[path] = value
        need(row_raw == declared['evidence_files'], 'full declared raw receipt evidence')
    need(input_union == receipts_meta['declared_input_refs'] and len(input_union) == 951,
         'complete951 declared input union')
    need(raw_union == receipts_meta['declared_raw_evidence_refs'] and len(raw_union) == 574,
         'complete574 raw evidence declarations')
    need(collections.Counter(r['status'] for r in observed_receipts)
         == {'command_passed_not_proof_accepted': 114, 'resource_stopped': 1}, 'exact115 command outcomes')
    for path, digest in {**input_union, **raw_union, **receipt_union}.items():
        merge(path, digest)
    failed = observed_receipts[-1]
    need(result['commands'][-1]['label'] == 'compile_AguaLArenaPoolCopy0'
         and root['failure_receipt'] == parameters['failed_receipt_declared'] == peer['failed_receipt']
         and result['commands'][-1]['receipt_sha256'] == root['failure_receipt']['sha256'], 'exact failed command anchor')
    need(failed['elapsed_seconds'] == root['elapsed_seconds'] == peer['failure_elapsed_seconds'] == 300.14434465199884
         and failed['stop_action'] == root['stop_action'] == peer['stop_action'], 'unrounded exact failure evidence')

    need(markers['marker_count'] == len(markers['markers']) == 689
         and markers['copy_count'] == len(markers['copies']) == 577, 'complete marker/copy metadata')
    kinds = collections.Counter()
    marker_map = {}
    for name, item in markers['markers'].items():
        need(item['original_path'] == str(B / 'compiled' / (name + '.json'))
             and item['record']['module'] == name and item['kind'] == item['record']['kind'], 'exact marker metadata')
        kinds[item['kind']] += 1; marker_map[item['original_path']] = item['sha256']
    need(kinds == markers['kind_counts'] == {'compiled': 112, 'reused_partial_certificate': 577}, 'marker boundary')
    for name, item in markers['copies'].items():
        need(item['original_path'] == str(B / 'copies' / (name + '.json'))
             and item['record']['module'] == name, 'copy metadata identity')
        marker_map[item['original_path']] = item['sha256']
    need(marker_map == markers['checked_files'], 'complete1266 marker/copy declaration map')
    for path, digest in marker_map.items():
        merge(path, digest)
    rows = census_meta['rows']
    need(census_meta['root'] == str(B) and census_meta['content_hashing_performed'] is False, 'metadata-only census')
    census = {'file_count': census_meta['file_count'],
              'directory_count_including_root': census_meta['directory_count_including_root'],
              'regular_file_bytes': census_meta['total_file_bytes']}
    need(len({r['path'] for r in rows}) == len(rows)
         and sum(r['kind'] == 'file' for r in rows) == census['file_count'] == 12411
         and sum(r['kind'] == 'directory' for r in rows) == census['directory_count_including_root'] == 718
         and sum(r['size_bytes'] for r in rows if r['kind'] == 'file') == census['regular_file_bytes'] == 99063667,
         'exact declared census reconstruction')

    prior = doc(parameters['prior_history'])
    need(history_meta['accepted_prior_history'] == parameters['prior_history']
         and parameters['prior_history']['sha256'] == 'f4ff46595461716b672b384ed4ebd099d2f0425e1ada183411a64e0c637f477f',
         'accepted actual prior history, never support substitute')
    prior_leaders = history_meta['prior_leaders']
    prior_controls = prior['all_known_control_pids']
    need(history_meta['prior_controls'] == prior_controls
         and history_meta['prior_jobs'] == prior['jobs'], 'all prior vectors/jobs preserved')
    need(len(prior_leaders) == 467 and len(prior_controls) == 42 and len(prior['jobs']) == 7
         and sum(job['session_id'] is None for job in prior['jobs']) == 1, 'genuine prior null-session and exact prior scope')
    need(leaders == history_meta['new_leaders'] == receipts_meta['new_recorded_leaders']
         and history_meta['all_recorded_leaders'] == prior_leaders + leaders, 'complete582 recorded leader vector')
    need(history_meta['new_control_pids'] == [132226, 132228, 132229, 132230, 132233]
         and history_meta['new_producer_parent_ids'] == [132233]
         and history_meta['all_control_pids'] == sorted(set(prior_controls) | set(history_meta['new_control_pids'])),
         'closed47 control union')
    ancestry = history_meta['recorded_launcher_ancestry']
    need([(row['pid'], row['ppid']) for row in ancestry] == [(132230,132229),(132229,132228),(132228,132226),(132226,599),(599,0)],
         'exact retained ancestry to persistent service599 boundary')
    scanner_ref = ref(E / 'launch-persistent-string-promotion-actual-v9.py', 'c56b5ef1ceab031936659f1c95c5d086150a3127f5d7303032e373a3fcfa9a6f')
    scanner_source = raw(scanner_ref); merge(scanner_ref['path'], scanner_ref['sha256'])
    scanner_names = {'require', 'integer', 'parse_proc_stat'}
    scanner_nodes = [node for node in ast.parse(scanner_source).body if isinstance(node, ast.FunctionDef) and node.name in scanner_names]
    need(len(scanner_nodes) == 3, 'exact pure raw-stat parser functions')
    parser_scope = {'re': re}
    exec(compile(ast.Module(body=scanner_nodes, type_ignores=[]), '<source-only-retained-ancestry-parser>', 'exec', dont_inherit=True, optimize=0), parser_scope)
    for row in ancestry:
        need(parser_scope['parse_proc_stat'](row['raw_stat'], row['pid']) == row, 'all retained raw/structured ancestor identities')
    need(sorted(row['pid'] for row in ancestry[:-1]) == [132226,132228,132229,132230]
         and sorted({row['ppid'] for row in leaders}) == [132233], 'only retained service599 excluded from concrete new controls')
    preflight = retained(OUTER / 'preflight.json')
    need(preflight['root_scheduling_gate']['leaders'] == prior_leaders
         and preflight['root_scheduling_gate']['required_absent_pids'] == prior_controls, 'actual prior preflight boundary')
    prior_scan = preflight['prior_group_scan']
    need(not prior_scan['members'] and not prior_scan['errors'] and not prior_scan['disappeared'], 'retained prior scan completeness')
    need(prior_scan['groups'] == sorted({x['pgrp'] for x in prior_leaders}), 'retained467 prior groups')
    history_ref = parameters['complete_history']
    history = doc(history_ref)
    for key, expected in {'prior_leaders': prior_leaders, 'prior_controls': prior_controls,
                          'new_leaders': leaders, 'new_controls': history_meta['new_control_pids'],
                          'leaders': prior_leaders + leaders, 'required_absent_pids': history_meta['all_control_pids'],
                          'actual_tool_chunks': parameters['actual_tool_chunks']}.items():
        need(history[key] == expected, 'exact complete history vector: ' + key)
    need(history['proof_acceptance'] is False and history['full_port_complete'] is False,
         'source history cannot imply proof acceptance')
    merge(history_ref['path'], history_ref['sha256'])

    collection = doc(parameters['actual_failed_guard_collection']); template = doc(parameters['guard_command_template'])
    outcome = retained(OUTER / 'outer-outcome.json')
    need(collection['session_id'] == 70628 and [x['tool_result']['chunk_id'] for x in [collection['start'], *collection['collections']]]
         == parameters['actual_tool_chunks'], 'complete seven actual returns')
    need(outcome['root_gate_path'] == template['argv'][-2] and template['argv'][-1] is None, 'exact reviewed guard path')
    merge(outcome['root_gate_path'], outcome['root_gate_sha256'])
    for key in ('actual_failed_guard_collection', 'guard_command_template', 'prior_history'):
        merge(parameters[key]['path'], parameters[key]['sha256'])

    source_plan_ref = ref(C / 'persistent-string-promotion-launcher-candidate-v11.json', '5dc538339ccb3f91b84a94fb17ddae280ca55b84555ed380a1988944ac71176e')
    source_plan = doc(source_plan_ref); merge(source_plan_ref['path'], source_plan_ref['sha256'])
    source_pins_ref = ref(C / 'persistent-string-promotion-linux-source-pins-v6.json', '91599ccf9b8d00652b937ea8dbd6ff0812f7c57da22f9dda2b896d40922518d6')
    source_pins = doc(source_pins_ref); merge(source_pins_ref['path'], source_pins_ref['sha256'])
    for descriptor in source_plan['static_provenance'].values():
        merge(descriptor['path'], descriptor['sha256'])
    for name, expected in [('AguaLArenaPoolCopy0', '51671305ba1c9b5ea92a060a8461e0be228f1f1f839b5f25d3ea70dd1f6a564d'),
                           ('AguaLArenaPoolCopy0Loop', '9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6')]:
        need(source_pins[name] == expected and input_union[str(B / (name + '.v'))] == expected, 'failed current/staged source provenance')
        merge(R / 'rocq' / (name + '.v'), expected); merge(B / (name + '.v'), expected)

    old_source = raw(ref(OLD / 'worker.py', '19e8e4ae57b7e973a2f38f4409fcae19938413f793669d0a50cb1d0a79df736a')).decode()
    old_recipe = doc(ref(OLD / 'launch-recipe.json', '1b66732ff31c54b89db0771fa6dd4aea6ba9d9ea76633c77e2579aa5cc0769ee'))
    old_launcher = raw(ref(OLD_ROOT / 'launch.py', 'aca32de3871608c89ec2b37d5e4040ac984abd77962f9cf27d98d315de99aacf')).decode()
    old_template = doc(ref(OLD_ROOT / 'command-template.json', '543c9a437030a82c007e54e06e988daabde2d621a59e7d9ebd0507cf6a09e8c8'))
    loader_bytes = raw(ref(OLD / 'exact-source-dispatch-guard.py.txt', '3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694'))
    derive_bytes = raw(parameters['derive_source'])
    namespace = {'__name__': 'owned_pure_source_derivation'}
    exec(compile(derive_bytes, parameters['derive_source']['path'], 'exec', dont_inherit=True, optimize=0), namespace)
    for key in ('python', 'runner'):
        merge(old_recipe[key]['path'], old_recipe[key]['sha256'])
    new_worker, conservation, delta = namespace['derive_worker'](old_source, pins, history_ref['path'], history, census, failed, len(prior_scan['groups']))
    new_launcher, root_conservation = namespace['derive_root_launcher'](old_launcher, history)
    worker_ref = ref(H / 'worker.py', sha(new_worker.encode()))
    loader_ref = ref(H / 'exact-source-dispatch-guard.py.txt', sha(loader_bytes))
    exact_inputs = {**pins, worker_ref['path']: worker_ref['sha256'], loader_ref['path']: loader_ref['sha256']}
    worker_argv = [old_recipe['python']['path'], '-I', '-B', '-c', loader_bytes.decode(), worker_ref['path'], worker_ref['sha256']]
    runner_argv = old_recipe['runner_command_argv'][:old_recipe['runner_command_argv'].index('--input')]
    runner_argv[runner_argv.index('--evidence') + 1] = namespace['JOBS']
    for path in sorted(exact_inputs): runner_argv.extend(['--input', path])
    outputs = [namespace['DEST'] + '/' + name for name in ('inventory-before.json', 'inventory-after.json', 'whole-failed-generation.tar.gz', 'archive-manifest.json')]
    for path in outputs: runner_argv.extend(['--output', path])
    runner_argv.extend(['--', *worker_argv])
    recipe = {**old_recipe, 'schema': 'persistent_string_promotion_generation6_preservation_source_recipe_v1',
              'destination': namespace['DEST'], 'exact_input_sha256': dict(sorted(exact_inputs.items())),
              'expected_output_paths': outputs, 'history': history_ref, 'failed_proof_history': history_ref,
              'job_evidence_root': namespace['JOBS'], 'worker': worker_ref, 'loader': loader_ref,
              'worker_command_argv': worker_argv, 'runner_command_argv': runner_argv,
              'future_root_admission': {**old_recipe['future_root_admission'], 'all_required_control_pids': history['required_absent_pids'],
                                        'fresh_complete_leader_scan_count': len(history['leaders'])}}
    need(recipe['policy'] == {'lock': '/workspace/.proof-linux/proof.lock', 'reserve_bytes': 7*2**30,
                             'rss_cap_bytes': 2*2**30, 'sampling_seconds': 0.1, 'timeout_seconds': 600}, 'unchanged preservation policy')
    launcher_ref = ref(RH / 'launch.py', sha(new_launcher.encode()))
    command_template = json.loads(json.dumps(old_template))
    for key in ('schema', 'actual_tool_collection_schema', 'outer_outcome_schema'):
        command_template[key] = command_template[key].replace('generation5', 'generation6')
    command_template['argv'][5:8] = [launcher_ref['path'], launcher_ref['sha256'], namespace['REVIEW']]
    need(command_template['argv'][-1] is None and len(command_template['argv']) == 9, 'inert nine-field root launch template')
    root_conservation['unchanged_root_loader_sha256'] = sha(old_template['argv'][4].encode())
    all_outputs = ['worker.py', 'exact-source-dispatch-guard.py.txt', 'launch-recipe.json',
                   'conservation.json', 'main-delta.diff', 'root-launcher-conservation.json', 'complete-control-pins.json', 'generation.json']
    need(all(not (H / name).exists() for name in all_outputs) and not RH.exists(), 'exclusive source outputs')
    RH.mkdir()
    put(H / 'worker.py', new_worker.encode()); put(H / 'exact-source-dispatch-guard.py.txt', loader_bytes)
    recipe_ref = save(H / 'launch-recipe.json', recipe); save(H / 'conservation.json', conservation); put(H / 'main-delta.diff', delta.encode())
    save(H / 'root-launcher-conservation.json', root_conservation); put(RH / 'launch.py', new_launcher.encode())
    template_ref = save(RH / 'command-template.json', command_template)
    controls = {'checked_files_declared_only': dict(sorted(pins.items())), 'source_and_retained_metadata_read': metadata_read,
                'declared_command_input_count': len(input_union), 'declared_raw_evidence_count': len(raw_union),
                'declared_receipt_count': len(receipt_union), 'marker_count': 689, 'copy_metadata_count': 577,
                'native_payload_bytes_opened_or_hashed': False, 'actual_worker_or_archive_executed': False,
                'proof_acceptance': False, 'full_port_complete': False}
    save(H / 'complete-control-pins.json', controls)
    report = {'schema': 'persistent_string_promotion_generation6_preservation_source_generation_v1',
              'worker': worker_ref, 'recipe': recipe_ref, 'launcher': launcher_ref, 'root_command_template': template_ref,
              'worker_pin_count': len(pins), 'runner_input_count': len(exact_inputs), 'commands': 115, 'markers': 689,
              'history_leaders': 582, 'history_controls': 47, 'actual_tool_session': 70628,
              'native_payload_bytes_opened_or_hashed': False, 'actual_worker_or_archive_executed': False,
              'proof_acceptance': False, 'full_port_complete': False}
    save(H / 'generation.json', report)
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
