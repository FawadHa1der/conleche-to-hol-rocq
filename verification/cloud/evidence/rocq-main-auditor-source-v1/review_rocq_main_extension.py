#!/usr/bin/env python3
"""Read-only completed Main partial-extension evidence auditor, producer 1b44 only.

Reuses pinned 35c pure evidence/alias/receipt helpers without changing that
verifier or its dispatcher. Never executes proof commands, copies, or locks.
"""
import sys
sys.dont_write_bytecode = True
import argparse
import hashlib
import json
import math
from pathlib import Path

CLOUD = Path(__file__).resolve().parent
IMPORTS = {
    'review_rocq_extension_v3.py': '35c6196546c0394ee37eb7136a9f73b9d28b31b411d77eb90c2d5aa242778281',
    'rocq_extend_main_partial.py': '1b44c32cb467adc288cc06d108c9eb6cc33251a1c5f862f091884d71f2a88ad2',
}
PRODUCER_SHA = IMPORTS['rocq_extend_main_partial.py']
def fail(message):
    raise RuntimeError(message)
def sha(path):
    with Path(path).open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()
SELF_SHA = sha(__file__)
for name, digest in IMPORTS.items():
    if sha(CLOUD / name) != digest:
        fail('pinned Main auditor import changed: ' + name)
import review_rocq_extension_v3 as reviewed
import rocq_extend_main_partial as partial
PINNED = {**reviewed.PINNED, **IMPORTS}
full, ROOT, GIB = reviewed.full, reviewed.ROOT, reviewed.GIB
Audit, anchor, false_flags, path_arg = reviewed.Audit, reviewed.anchor, reviewed.false_flags, reviewed.path_arg
strict_json, policy, check_receipt = reviewed.strict_json, reviewed.policy, reviewed.check_receipt
snapshot_index, inherited_policies = reviewed.snapshot_index, reviewed.inherited_policies

def code_guard():
    if sha(__file__) != SELF_SHA:
        fail('Main completed auditor source changed')
    for name, digest in PINNED.items():
        if sha(CLOUD / name) != digest:
            fail('pinned Main auditor helper changed: ' + name)
    reviewed.code_guard()
    partial.code_guard()
code_guard()

def validate_request(request, build, prefix, audit):
    if type(request) is not dict or set(request) != reviewed.PARTIAL_KEYS:
        fail('unexpected Main request fields or unsupported resume/options')
    for key in reviewed.NUMERIC:
        value = request[key]
        if type(value) not in (int, float) or not math.isfinite(value) or value <= 0:
            fail('invalid Main request resource number: ' + key)
    if type(request['source_root']) is not list:
        fail('source roots must be an explicit list')
    for value in request['source_root']:
        path_arg(value, audit)
    for key in reviewed.PATHS & set(request):
        path_arg(request[key], audit)
    for key in request:
        if key.endswith('_sha256'):
            anchor(request[key])
    if path_arg(request['build']) != build or path_arg(request['prefix']) != prefix:
        fail('request build/prefix differs from selected Main result')
    if any(request[key] != value for key, value in partial.PROFILE.items()):
        fail('Main request fixed profile differs')
    if request['resource_contract'] != partial.resource_contract():
        fail('Main resource contract differs')

def verify_completed_main_extension(result_path, expected_result_sha256, expected_identity_sha256, expected_request_sha256, prefix):
    """Read only; all anchors must come from the caller's independent review."""
    for value in (expected_result_sha256, expected_identity_sha256, expected_request_sha256):
        anchor(value)
    code_guard()
    audit = Audit()
    result_path, prefix = (audit.bind(result_path), audit.bind(prefix))
    build = result_path.parent
    audit.bind(__file__)
    for name in PINNED:
        audit.bind(CLOUD / name)
    result = audit.json(result_path, expected_result_sha256)
    identity = audit.json(build / 'identity.json', expected_identity_sha256)
    request = audit.json(build / 'request.json', expected_request_sha256)
    false_flags(result)
    false_flags(identity)
    driver = result.get('driver_sha256')
    if driver != PRODUCER_SHA or result_path.name != 'main-partial-extension-result.json':
        fail('unsupported Main result filename or frozen driver')
    if result.get('schema') != 'rocq_main_partial_extension_result_v1' or identity.get('schema') != 'rocq_main_partial_extension_identity_v1':
        fail('unsupported Main result/identity schema')
    status = 'partial_origin_extension_recursive_kernel_check_passed'
    if result.get('status') != status or 'exception' in result or result.get('recursive_kernel_checked') is not True:
        fail('complete passed whole-kernel result required')
    if identity.get('driver_sha256') != driver or result.get('identity_sha256') != expected_identity_sha256:
        fail('result/identity anchor linkage differs')
    validate_request(request, build, prefix, audit)
    plan_path, pins_path = (path_arg(request['plan'], audit), path_arg(request['source_pins'], audit))
    plan = audit.json(build / 'source-plan.json', identity['plan_sha256'])
    pins = audit.json(build / 'source-pins.json', identity['source_pins_sha256'])
    if audit.json(plan_path, identity['plan_sha256']) != plan or audit.json(pins_path, identity['source_pins_sha256']) != pins:
        fail('external/staged source controls differ')
    false_flags(plan)
    order, entries, targets = full.validate_plan(plan)
    if 'module_count' in plan and (type(plan['module_count']) is not int or plan['module_count'] != len(order)) or ('schema' in plan and (type(plan['schema']) is not int or plan['schema'] != 1)):
        fail('source plan schema/count differs')
    if pins != {name: row['sha256'] for name, row in entries.items()}:
        fail('complete exact source pins required')
    roots = [audit.bind(ROOT), *[path_arg(path, audit) for path in request['source_root']]]
    for name in order:
        source = audit.bind(ROOT / entries[name]['path'])
        if not any((source.is_relative_to(root) for root in roots)):
            fail('current source outside anchored allowed roots')
        audit.remember(source, entries[name]['sha256'])
        audit.remember(build / (name + '.v'), entries[name]['sha256'])

    def verify_origin():
        return partial.verify_origin(path_arg(request['partial_result']), request['partial_result_sha256'], prefix)
    origin_result = path_arg(request['partial_result'], audit)
    audit.topology(origin_result.parent)
    certificate = audit.json(origin_result, request['partial_result_sha256'])
    preflight = audit.json(origin_result.parent / 'preflight.json', certificate['preflight_sha256'])
    original_build = path_arg(preflight['origin_build'], audit)
    original_identity_sha = anchor(certificate['origin_identity_sha256'])
    if preflight['origin_identity_sha256'] != original_identity_sha:
        fail('partial certificate/preflight original identity differs')
    audit.topology(original_build)
    original_identity = audit.json(original_build / 'identity.json', original_identity_sha)
    provenance_records = original_identity['source_provenance']['records']
    if type(provenance_records) is not dict:
        fail('original source provenance records must be an object')
    for path, digest in provenance_records.items():
        if type(path) is not str or not Path(path).is_absolute():
            fail('original producer provenance path must be absolute')
        audit.remember(path, digest, True)
    origin = verify_origin()
    audit.absorb(origin)
    inherited = inherited_policies(audit, origin)
    reused = full.select_reuse(origin['modules'], plan)
    if not reused:
        fail('extension must have a verified reusable subset')
    compiled = [name for name in order if name not in reused]
    snapshots = snapshot_index(origin, build)
    for source, row in snapshots.items():
        audit.remember(source, row['sha256'], True)
        audit.remember(row['snapshot'], row['sha256'], True)
    expected_snapshots = {row['snapshot'] for row in snapshots.values()}
    audit.tree(build / 'origin-evidence', expected_snapshots)
    inventory = origin
    for relative, digest in inventory['library_sha256'].items():
        audit.remember(prefix / relative, digest)
    for path in full.runtime_paths(prefix).values():
        audit.bind(path)
    index = {'metadata': snapshots,
        'origin_artifacts': origin['artifacts']}
    expected_identity = {'driver_sha256': driver,
        'plan_sha256': sha(plan_path),
        'source_pins_sha256': sha(pins_path),
        'runtime': full.runtime_paths(prefix),
        'library_sha256': inventory['library_sha256'],
        'tool_sha256': inventory['tool_sha256'],
        'reused_modules': sorted(reused),
        'compile_modules': compiled,
        'proof_acceptance': False,
        'full_port_complete': False}
    index.update(partial_certificate=origin['certificate'], partial_certificate_sha256=origin['certificate_sha256'], partial_preflight_sha256=origin['preflight_sha256'], partial_kernel_receipt=origin['partial_kernel_receipt'], original_build=origin['original_build'], original_identity_sha256=origin['original_identity_sha256'], all_origin_generations_must_remain_unchanged=True)
    expected_identity.update(schema='rocq_main_partial_extension_identity_v1', pinned_helpers={**partial.PINNED, **full.FROZEN}, resource_contract=partial.resource_contract(), request_sha256=expected_request_sha256, partial_certificate_sha256=origin['certificate_sha256'], partial_preflight_sha256=origin['preflight_sha256'], original_identity_sha256=origin['original_identity_sha256'])
    controls = [build / name for name in ('identity.json', 'request.json', 'source-plan.json', 'source-pins.json', 'origin-index.json')]
    controls += [plan_path, pins_path, Path(origin['certificate']), Path(origin['build']) / 'preflight.json', CLOUD / 'rocq_extend_main_partial.py', *[CLOUD / name for name in [*partial.PINNED, *full.FROZEN]]]
    actual_index = audit.json(build / 'origin-index.json', identity['origin_index_sha256'])
    if actual_index != index:
        fail('complete origin snapshot/artifact index differs')
    expected_identity['origin_index_sha256'] = sha(build / 'origin-index.json')
    if identity != expected_identity:
        fail('complete identity reconstruction differs')
    controls = list(dict.fromkeys((audit.bind(path) for path in controls)))
    for path in controls:
        audit.remember(path, metadata=True)
    tools = {name: prefix / 'bin' / name for name in ('coqc', 'coqchk', 'coqdep', 'ocamlc')}
    tool_hashes = inventory['tool_sha256']
    full.verify_dependency_receipts(plan, build, prefix, controls, tool_hashes)
    dep_sort = audit.json(build / 'coqdep.json')
    dep_adj = audit.json(build / 'dependency-adjacency.json')
    sorted_order = dep_sort['order']
    reserve = int(request['reserve_gib'] * GIB)
    commands, policies = ([], {})
    dep_inputs = [build / (name + '.v') for name in order] + controls
    for label, ref, command in (('coqdep_sort', dep_sort, [str(tools['coqdep']), '-sort', '-R', '.', 'ConLeche'] + [n + '.v' for n in order]), ('coqdep_adjacency', dep_adj, [str(tools['coqdep']), '-R', '.', 'ConLeche'] + [n + '.v' for n in order])):
        expected = policy(120, GIB, reserve)
        check_receipt(audit, ref, command, build, dep_inputs, [], tool_hashes['coqdep'], expected)
        commands.append({'label': label,
        'receipt': ref['receipt'],
        'receipt_sha256': ref['receipt_sha256']})
        policies[label] = expected
    for suffix in ('.v', '.vo'):
        audit.files(build, '*' + suffix, [build / (name + suffix) for name in order])
    audit.files(build / 'compiled', '*.json', [build / 'compiled' / (name + '.json') for name in order])
    audit.files(build / 'copies', '*.json', [build / 'copies' / (name + '.json') for name in reused])
    partial.verify_modules(plan, build, origin, reused, tools, controls)
    for name in sorted_order:
        marker = audit.json(build / 'compiled' / (name + '.json'))
        false_flags(marker, required=True)
        audit.remember(build / (name + '.vo'), marker['object_sha256'])
        if name in reused:
            false_flags(audit.json(build / 'copies' / (name + '.json'), marker['copy_receipt_sha256']))
            continue
        expected = partial.compile_policy(name, entries[name]['sha256'])
        inputs = [build / (name + '.v')] + [build / (dep + '.vo') for dep in entries[name]['imports']] + controls
        command = [str(tools['coqc']), '-q', '-R', '.', 'ConLeche', name + '.v']
        check_receipt(audit, marker, command, build, inputs, [build / (name + '.vo')], tool_hashes['coqc'], expected)
        label = 'compile_' + name
        commands.append({'label': label,
        'receipt': marker['receipt'],
        'receipt_sha256': marker['receipt_sha256']})
        policies[label] = expected
    kernel = result['kernel_receipt']
    command = [str(tools['coqchk']), '-silent', '-o', '-R', '.', 'ConLeche'] + ['ConLeche.' + name for name in targets]
    inputs = [build / (name + suffix) for name in sorted_order for suffix in ('.v', '.vo')] + controls
    expected = policy(request['audit_seconds'], int(request['audit_rss_gib'] * GIB), reserve)
    _, attempt = check_receipt(audit, kernel, command, build, inputs, [], tool_hashes['coqchk'], expected)
    summary = full.fresh.kernel_summary((attempt / 'command.log').read_text())
    commands.append({'label': 'recursive_kernel',
        'receipt': kernel['receipt'],
        'receipt_sha256': kernel['receipt_sha256']})
    policies['recursive_kernel'] = expected
    if result['commands'] != commands:
        fail('complete terminal command sequence differs')
    audit.files(build / 'evidence', '*/receipt.json', [Path(row['receipt']) for row in commands])
    audit.files(build / 'evidence', '*', [Path(row['receipt']).parent for row in commands], directories=True)
    expected_result = {'status': status,
        'driver_sha256': driver,
        'proof_acceptance': False,
        'full_port_complete': False,
        'commands': commands,
        'targets': targets,
        'source_modules': len(order),
        'compiled_modules': len(compiled),
        'reused_modules': len(reused),
        'recursive_kernel_checked': True,
        'assumption_categories': summary,
        'kernel_receipt': kernel,
        'identity_sha256': expected_identity_sha256}
    expected_result.update(schema='rocq_main_partial_extension_result_v1', resource_contract=partial.resource_contract(), partial_certificate_sha256=origin['certificate_sha256'], partial_preflight_sha256=origin['preflight_sha256'], original_identity_sha256=origin['original_identity_sha256'], scope='fresh Main partial-origin extension execution only; independent source/correspondence acceptance required')
    if result != expected_result or any((type(result[k]) is not int for k in ('source_modules', 'compiled_modules', 'reused_modules'))):
        fail('whole result reconstruction/counts differ')
    if verify_origin() != origin:
        fail('complete origin changed during review')
    audit.recheck()
    if full.fresh.libraries(prefix) != inventory['library_sha256']:
        fail('complete toolchain inventory changed before review completed')
    code_guard()
    audit.check_bindings()
    return {'schema': 'rocq_main_completed_extension_readonly_review_v1',
        'status': 'execution_evidence_verified',
        'verifier_sha256': SELF_SHA,
        'helpers': PINNED,
        'driver_sha256': driver,
        'build': str(build),
        'prefix': str(prefix),
        'anchors': {'result_sha256': expected_result_sha256,
        'identity_sha256': expected_identity_sha256,
        'request_sha256': expected_request_sha256},
        'source_plan_sha256': identity['plan_sha256'],
        'source_pins_sha256': identity['source_pins_sha256'],
        'targets': targets,
        'source_modules': len(order),
        'reused_modules': len(reused),
        'compiled_modules': len(compiled),
        'commands': commands,
        'resource_policies': policies,
        'kernel_receipt': kernel,
        'assumption_categories': summary,
        'inherited_resource_policies': inherited,
        'inherited_policy_scope': 'Raw inherited policy fields and receipt linkage verified; original configurable CLI resource authorization is not present in b640 identity and is not invented or retrofitted.',
        'metadata_sha256': audit.metadata,
        'artifact_sha256': audit.artifacts,
        'path_bindings': audit.bindings,
        'outer_process_exit_status': None,
        'compiler_or_kernel_executed': False,
        'proof_acceptance': False,
        'full_port_complete': False,
        'usable_as_origin': False,
        'scope': 'read-only command/provenance/kernel evidence review; independent mathematical correspondence acceptance remains required'}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('result', 'prefix'):
        parser.add_argument('--' + name, type=Path, required=True)
    for name in ('result-sha256', 'identity-sha256', 'request-sha256'):
        parser.add_argument('--' + name, required=True)
    args = parser.parse_args()
    report = verify_completed_main_extension(args.result, args.result_sha256, args.identity_sha256,
                                              args.request_sha256, args.prefix)
    print(json.dumps(report, indent=2, sort_keys=True, allow_nan=False))

if __name__ == '__main__':
    main()
