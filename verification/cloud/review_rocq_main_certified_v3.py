#!/usr/bin/env python3
"""Read-only completed evidence audit for exactly consumer d739 and issuer f8ec.

No producer invocation, certificate issuance, filesystem output or acceptance.
Explicit caller anchors and all original generations remain mandatory.
"""
import sys
sys.dont_write_bytecode = True
import argparse
import hashlib
import json
from pathlib import Path

CLOUD = Path(__file__).resolve().parent
PRODUCER_SHA = 'd7396223ad510c021be1fc245c0976fd93bb1d92b8bbf63de7ef500467a63953'
ISSUER_SHA = 'f8ecf4fd3143d4e01d5b7872d38a07e70929aadcff08cc906e8fe2f778ae7304'
SOURCE_REVIEW_SHA = '8dde18fbf56be97ad949d6309c91d947a85d4289d5a36761c416410c19667b62'
PRODUCER = CLOUD / 'rocq_extend_main_certified_v3.py'
ISSUER = CLOUD / 'rocq_main_origin_certificate_v5.py'
RESULT_NAME = 'certified-main-extension-v3-result.json'
FLAGS = {'proof_acceptance': False, 'full_port_complete': False}

def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

SELF_SHA = sha(__file__)
if sha(ISSUER) != ISSUER_SHA:
    raise RuntimeError('frozen certificate issuer changed')
import rocq_main_origin_certificate_v5 as issuer

review = issuer.main_audit
ext, profile = review.full, review.partial
HELPERS = {'rocq_main_origin_certificate_v5.py': ISSUER_SHA,
           'review_rocq_main_extension.py': issuer.AUDITOR_SHA,
           **review.PINNED}
# This order is the producer's literal child-control order (not an import order).
CONTROL_NAMES = ['rocq_main_origin_certificate_v5.py', 'review_rocq_main_extension.py',
    'rocq_extend_main_partial.py', 'review_rocq_extension_v3.py', 'rocq_extend_partial_v3.py',
    'rocq_extend.py', 'rocq_partial.py', 'rocq_fresh.py', 'rocq_dependencies.py', 'linux_job.py']
HELPERS = {name: HELPERS[name] for name in CONTROL_NAMES}
PINNED = {'rocq_extend_main_certified_v3.py': PRODUCER_SHA, **HELPERS}

def fail(message):
    raise RuntimeError(message)

def code_guard():
    if sha(__file__) != SELF_SHA:
        fail('completed auditor source changed')
    for name, expected in PINNED.items():
        if sha(CLOUD / name) != expected:
            fail('frozen completed auditor dependency changed: ' + name)
    issuer.code_guard()

def resource_contract():
    return {'schema': 'rocq_certified_main_extension_linux_profile_v3',
            'fixed_main_profile': profile.resource_contract()}

def absolute(value):
    if type(value) is not str or not value or not Path(value).is_absolute():
        fail('explicit absolute lexical path required')
    return Path(value)

def reference(path, digest):
    review.anchor(digest)
    return {'path': str(Path(path).absolute()), 'sha256': digest}

class Observation(review.Audit):
    """One retained observer, including raw kernel evidence and owned leaves."""
    def __init__(self):
        super().__init__()
        self.owned = {}

    def own(self, path):
        path = Path(path).absolute()
        identity = issuer.exclusive_file_identity(path)
        if str(path) in self.owned:
            issuer.exact(identity, self.owned[str(path)], 'retained exclusive file identity')
        self.owned[str(path)] = identity
        self.bind(path)

    def recheck(self):
        super().recheck()
        for path, identity in self.owned.items():
            issuer.exact(issuer.exclusive_file_identity(path), identity, 'exclusive file identity at completion')
        self.check_bindings()

def validate_plan(plan):
    issuer.keys(plan, {'schema', 'scope', 'module_count', 'order', 'modules', 'targets', *FLAGS}, 'source plan')
    review.false_flags(plan)
    if (type(plan['schema']) is not int or plan['schema'] != 1 or
            type(plan['module_count']) is not int or type(plan['scope']) is not str or not plan['scope'] or
            type(plan['order']) is not list or type(plan['targets']) is not list or type(plan['modules']) is not dict):
        fail('unsupported source plan schema')
    for name, row in plan['modules'].items():
        issuer.keys(row, {'path', 'sha256', 'imports'}, 'source module')
        if type(name) is not str or type(row['imports']) is not list or type(row['path']) is not str or not row['path']:
            fail('invalid source module')
        review.anchor(row['sha256'])
    order, entries, targets = ext.validate_plan(plan)
    if plan['module_count'] != len(order):
        fail('source module count differs')
    return order, entries, targets

REQUEST_KEYS = {'certificate', 'certificate_sha256', 'plan', 'plan_sha256', 'source_pins',
                'source_pins_sha256', 'prefix', 'build', 'source_root', 'resource_contract'}

def parse_launch(argv):
    if (type(argv) is not list or len(argv) < 2 or len(argv) % 2 or
            not all(type(x) is str for x in argv) or argv[:2] != ['python3', str(PRODUCER)]):
        fail('literal reviewed python3/producer argv required')
    parsed = {'source_root': [], 'resource_contract': resource_contract()}
    flags = {'--' + key.replace('_', '-'): key for key in REQUEST_KEYS - {'resource_contract'}}
    for offset in range(2, len(argv), 2):
        flag, value = argv[offset:offset + 2]
        key = flags.get(flag)
        if key is None or key in parsed and key != 'source_root':
            fail('unknown/duplicate launch option')
        if key == 'source_root':
            parsed[key].append(value)
        else:
            parsed[key] = value
    issuer.keys(parsed, REQUEST_KEYS, 'literal launch arguments')
    return parsed

def verify_launch(audit, request, launch_path, launch_sha, source_review_path, source_review_sha):
    if source_review_sha != SOURCE_REVIEW_SHA:
        fail('exact independently cleared consumer source review required')
    source_review = audit.json(source_review_path, source_review_sha)
    if (source_review.get('schema') != 'rocq_main_certified_consumer_root_source_review_v3' or
            source_review.get('status') != 'source_cleared_for_separate_completed_result_auditor_implementation' or
            source_review.get('consumer', {}).get('sha256') != PRODUCER_SHA or
            source_review.get('issuer', {}).get('sha256') != ISSUER_SHA or
            source_review.get('execution_authorization') is not False):
        fail('source review is not the frozen limited clearance')
    review.false_flags(source_review)
    launch = audit.json(launch_path, launch_sha)
    expected = {'schema': 'rocq_certified_main_extension_reviewed_launch_v3',
        'command_argv': launch.get('command_argv'), 'consumer': reference(PRODUCER, PRODUCER_SHA),
        'issuer': reference(ISSUER, ISSUER_SHA), 'source_review': reference(source_review_path, source_review_sha),
        'certificate': reference(request['certificate'], request['certificate_sha256']),
        'plan': reference(request['plan'], request['plan_sha256']),
        'source_pins': reference(request['source_pins'], request['source_pins_sha256']),
        'prefix': request['prefix'], 'build': request['build'], 'source_root': request['source_root'],
        'resource_contract': resource_contract(), 'execution_authorization': True, **FLAGS}
    issuer.exact(launch, expected, 'strict independently anchored launch')
    issuer.exact(parse_launch(launch['command_argv']), request, 'literal launch/request equality')

def absorb_origin(audit, origin):
    for path, binding in origin['path_bindings'].items():
        audit.bind(path)
        issuer.exact(audit.bindings[path], binding, 'certified original lexical binding')
    audit.absorb({'metadata': origin['metadata_sha256'], 'artifacts': origin['artifact_sha256']})
    roots = {Path(origin['certificate']).parent, Path(origin['payload']['build'])}
    roots.update(Path(path).parent for path in origin['metadata_sha256']
                 if Path(path).name in ('identity.json', 'preflight.json'))
    for root in sorted(roots):
        audit.topology(root)

def snapshot_checks(audit, build, origin):
    snapshots = review.snapshot_index({'build': origin['payload']['build'], 'metadata': origin['metadata_sha256']}, build)
    root = build / 'origin-evidence'
    paths = set()
    for original, row in snapshots.items():
        path = Path(row['snapshot'])
        paths.add(path)
        paths.update(p for p in path.parents if p != root and p.is_relative_to(root))
        audit.own(path)
        audit.remember(original, row['sha256'], True)
        audit.remember(path, row['sha256'], True)
    if set(root.rglob('*')) != paths or any(p.is_symlink() for p in paths):
        fail('exact snapshot directory/file tree differs')
    audit.topology(root)
    audit.tree(root, {row['snapshot'] for row in snapshots.values()})
    return snapshots

def destination_checks(audit, build, origin, inputs):
    if build.resolve(strict=True) != build or any(p.is_symlink() for p in (build, *build.parents)):
        fail('completed destination alias or relocation unsupported')
    protected = {Path(origin['payload']['build']), Path(origin['payload']['prefix']), Path(origin['certificate']).parent}
    protected.update(Path(p).parent for p in origin['metadata_sha256'] if Path(p).name in ('identity.json', 'preflight.json'))
    for path in protected:
        if build.is_relative_to(path) or path.is_relative_to(build):
            fail('completed destination overlaps a required generation')
    for path in [*origin['metadata_sha256'], *origin['artifact_sha256'], *inputs]:
        resolved = Path(path).resolve(strict=True)
        if resolved.is_relative_to(build) or build.is_relative_to(resolved):
            fail('completed destination overlaps a required original/current input')
    for directory in (build, build / 'compiled', build / 'copies', build / 'evidence', build / 'origin-evidence'):
        if directory.is_symlink() or not directory.is_dir():
            fail('owned destination directory must not be an alias')
        audit.bind(directory)

def copy_record(name, origin, build, dependencies):
    old = origin['payload']['modules'][name]
    return {'kind': 'certified_main_byte_copy_not_compilation', 'module': name,
        'origin_certificate': reference(origin['certificate'], origin['certificate_sha256']),
        'issuer_sha256': ISSUER_SHA, 'origin_main_build': origin['payload']['build'],
        'origin_main_kernel_receipt': origin['payload']['kernel_receipt'],
        'certified_module_with_complete_lineage': old, 'source': old['object'],
        'source_sha256': old['object_sha256'], 'destination_source': str(build / (name + '.v')),
        'module_source_sha256': old['source_sha256'], 'destination_object': str(build / (name + '.vo')),
        'object_sha256': old['object_sha256'], 'destination_prerequisites': dependencies, **FLAGS}

def reconstruct(audit, anchors, prefix):
    result_path = absolute(anchors['result']['path'])
    build = audit.bind(result_path).parent
    if result_path != build / RESULT_NAME:
        fail('exact unrelocated terminal result path required')
    for filename in (RESULT_NAME, 'identity.json', 'request.json', 'source-plan.json', 'source-pins.json',
                     'origin-index.json', 'coqdep.json', 'dependency-adjacency.json'):
        audit.own(build / filename)
    result = audit.json(result_path, anchors['result']['sha256'])
    identity = audit.json(build / 'identity.json', anchors['identity']['sha256'])
    request = audit.json(build / 'request.json', anchors['request']['sha256'])
    issuer.keys(request, REQUEST_KEYS, 'completed consumer request')
    for name in ('certificate', 'plan', 'source_pins', 'prefix', 'build'):
        audit.bind(absolute(request[name]))
    for key in ('certificate_sha256', 'plan_sha256', 'source_pins_sha256'):
        review.anchor(request[key])
    if (type(request['source_root']) is not list or len(request['source_root']) != len(set(request['source_root'])) or
            request['build'] != str(build) or audit.bind(request['prefix']) != prefix):
        fail('build/prefix/source roots differ')
    issuer.exact(request['resource_contract'], resource_contract(), 'fixed request resources')
    issuer.exact(reference(request['certificate'], request['certificate_sha256']), anchors['certificate'], 'independent certificate anchor')
    verify_launch(audit, request, anchors['launch']['path'], anchors['launch']['sha256'],
                  anchors['source_review']['path'], anchors['source_review']['sha256'])
    issuer.supported_prefix_topology(prefix)
    origin = issuer.verify_certificate(anchors['certificate']['path'], anchors['certificate']['sha256'])
    issuer.exact(origin['usable_only_by'], reference(PRODUCER, PRODUCER_SHA), 'concrete certified consumer')
    if (origin['schema'] != 'verified_main_origin_certificate_v5' or origin['issuer_sha256'] != ISSUER_SHA or
            origin['payload']['prefix'] != str(prefix) or origin['payload']['runtime'] != ext.runtime_paths(prefix)):
        fail('one-generation origin/runtime differs')
    absorb_origin(audit, origin)
    payload = origin['payload']
    issuer.supported_prefix_topology(prefix, payload['library_sha256'])
    if ext.fresh.libraries(prefix) != payload['library_sha256']:
        fail('complete original toolchain byte inventory differs')
    for relative, digest in payload['library_sha256'].items():
        audit.remember(prefix / relative, digest)
    for path in ext.runtime_paths(prefix).values():
        if not audit.bind(path).is_dir():
            fail('runtime directory missing')
    plan = audit.json(request['plan'], request['plan_sha256'])
    pins = audit.json(request['source_pins'], request['source_pins_sha256'])
    issuer.exact(audit.json(build / 'source-plan.json', request['plan_sha256']), plan, 'staged plan')
    issuer.exact(audit.json(build / 'source-pins.json', request['source_pins_sha256']), pins, 'staged pins')
    order, entries, targets = validate_plan(plan)
    issuer.exact(pins, {name: entries[name]['sha256'] for name in order}, 'complete source pins')
    roots = [audit.bind(ext.ROOT), *[audit.bind(absolute(path)) for path in request['source_root']]]
    if any(not root.is_dir() for root in roots):
        fail('source root must remain a directory')
    for name in order:
        source = audit.bind(ext.ROOT / entries[name]['path'])
        if not any(source.is_relative_to(root) for root in roots):
            fail('current source outside explicit roots')
        audit.remember(source, entries[name]['sha256'])
        audit.own(build / (name + '.v'))
        audit.own(build / (name + '.vo'))
        audit.remember(build / (name + '.v'), entries[name]['sha256'])
    destination_checks(audit, build, origin, [request['plan'], request['source_pins'],
                       *[ext.ROOT / entries[name]['path'] for name in order]])
    reused = ext.select_reuse(payload['modules'], plan)
    if not reused:
        fail('certified extension requires nonempty reusable closure')
    compiled = [name for name in order if name not in reused]
    snapshots = snapshot_checks(audit, build, origin)
    index = {'schema': 'rocq_certified_main_origin_index_v3', 'verified_certificate': origin,
        'metadata_snapshots': snapshots, 'all_original_generations_required': True, **FLAGS}
    index_sha = audit.remember(build / 'origin-index.json', metadata=True)
    issuer.exact(audit.json(build / 'origin-index.json'), index, 'complete certified origin index')
    expected_identity = {'schema': 'rocq_certified_main_extension_identity_v3', 'driver_sha256': PRODUCER_SHA,
        'pinned_helpers': HELPERS, 'resource_contract': resource_contract(), 'request_sha256': anchors['request']['sha256'],
        'plan_sha256': request['plan_sha256'], 'source_pins_sha256': request['source_pins_sha256'],
        'origin_certificate_sha256': anchors['certificate']['sha256'], 'origin_index_sha256': index_sha,
        'runtime': ext.runtime_paths(prefix), 'library_sha256': payload['library_sha256'],
        'tool_sha256': payload['tool_sha256'], 'reused_modules': sorted(reused), 'compile_modules': compiled, **FLAGS}
    issuer.exact(identity, expected_identity, 'strict completed identity')
    controls = [build / name for name in ('identity.json', 'request.json', 'source-plan.json', 'source-pins.json', 'origin-index.json')]
    controls += [audit.bind(request['plan']), audit.bind(request['source_pins']), Path(origin['certificate']), PRODUCER,
                 *[CLOUD / name for name in CONTROL_NAMES]]
    controls = list(dict.fromkeys(controls))
    for path in controls:
        audit.remember(path, metadata=True)
    tools = {name: prefix / 'bin' / name for name in ('coqdep', 'coqc', 'coqchk')}
    commands, policies = [], {}
    def command(label, ref, argv, inputs, outputs, expected_policy):
        issuer.keys(ref, {'receipt', 'receipt_sha256'}, 'command reference')
        absolute(ref['receipt']); review.anchor(ref['receipt_sha256'])
        audit.own(ref['receipt'])
        raw = audit.json(ref['receipt'], ref['receipt_sha256'])
        if type(raw.get('evidence_files')) is not dict:
            fail('raw command evidence inventory must be an object')
        for filename in raw['evidence_files']:
            if type(filename) is not str or Path(filename).name != filename:
                fail('raw evidence filename must be a single component')
            audit.own(Path(ref['receipt']).parent / filename)
        _, attempt = review.check_receipt(audit, ref, argv, build, inputs + controls, outputs,
                                         payload['tool_sha256'][Path(argv[0]).name], expected_policy)
        commands.append({'label': label, **ref})
        policies[label] = expected_policy
        return attempt
    dep_inputs = [build / (name + '.v') for name in order]
    dep_policy = profile.runner_policy(120, 1024 ** 3)
    dep_sort = audit.json(build / 'coqdep.json')
    issuer.keys(dep_sort, {'order', 'receipt', 'receipt_sha256'}, 'dependency sort')
    dep_adj = audit.json(build / 'dependency-adjacency.json')
    issuer.keys(dep_adj, {'imports', 'receipt', 'receipt_sha256'}, 'dependency adjacency')
    ref = lambda row: {key: row[key] for key in ('receipt', 'receipt_sha256')}
    attempt = command('coqdep_sort', ref(dep_sort), [str(tools['coqdep']), '-sort', '-R', '.', 'ConLeche'] +
        [name + '.v' for name in order], dep_inputs, [], dep_policy)
    sorted_order = ext.parse_sort((attempt / 'command.log').read_text(), plan)
    issuer.exact(dep_sort['order'], sorted_order, 'actual dependency sort')
    attempt = command('coqdep_adjacency', ref(dep_adj), [str(tools['coqdep']), '-R', '.', 'ConLeche'] +
        [name + '.v' for name in order], dep_inputs, [], dep_policy)
    adjacency = ext.fresh.dependency_adjacency((attempt / 'command.log').read_text(), entries, build, prefix)
    issuer.exact(dep_adj['imports'], adjacency, 'actual dependency adjacency')
    for name in sorted_order:
        source, obj = build / (name + '.v'), build / (name + '.vo')
        marker_path = build / 'compiled' / (name + '.json')
        audit.own(marker_path)
        marker = audit.json(marker_path)
        deps = ext.dependencies(name, entries, build)
        object_sha = audit.remember(obj)
        expected_marker = {'module': name, 'source_sha256': entries[name]['sha256'],
            'object_sha256': object_sha, 'dependencies': deps, **FLAGS}
        if name in reused:
            old = payload['modules'][name]
            if object_sha != old['object_sha256'] or any(deps[dep]['object_sha256'] != payload['modules'][dep]['object_sha256'] for dep in entries[name]['imports']):
                fail('destination copy/prerequisite differs from certified object')
            copy_path = build / 'copies' / (name + '.json')
            audit.own(copy_path)
            copy_sha = audit.remember(copy_path, metadata=True)
            issuer.exact(audit.json(copy_path), copy_record(name, origin, build, deps), 'both complete compiler/copy lineages')
            audit.remember(old['object'], object_sha)
            expected_marker.update(kind='reused_main_certificate', copy_receipt=str(copy_path), copy_receipt_sha256=copy_sha)
        else:
            expected_policy = profile.compile_policy(name, entries[name]['sha256'])
            command('compile_' + name, ref(marker), [str(tools['coqc']), '-q', '-R', '.', 'ConLeche', name + '.v'],
                    [source] + [build / (dep + '.vo') for dep in entries[name]['imports']], [obj], expected_policy)
            expected_marker.update(kind='compiled', resource_policy=expected_policy, **ref(marker))
        issuer.exact(marker, expected_marker, 'strict destination marker')
    kernel = result.get('kernel_receipt')
    attempt = command('recursive_kernel', kernel, [str(tools['coqchk']), '-silent', '-o', '-R', '.', 'ConLeche'] +
        ['ConLeche.' + name for name in targets], [build / (name + suffix) for name in sorted_order for suffix in ('.v', '.vo')],
        [], profile.runner_policy(3600, 16 * 1024 ** 3))
    summary = ext.fresh.kernel_summary((attempt / 'command.log').read_text())
    for suffix in ('.v', '.vo'):
        audit.files(build, '*' + suffix, [build / (name + suffix) for name in order])
    audit.files(build / 'compiled', '*.json', [build / 'compiled' / (name + '.json') for name in order])
    audit.files(build / 'copies', '*.json', [build / 'copies' / (name + '.json') for name in reused])
    audit.files(build / 'evidence', '*/receipt.json', [Path(row['receipt']) for row in commands])
    audit.files(build / 'evidence', '*', [Path(row['receipt']).parent for row in commands], directories=True)
    expected_result = {'schema': 'rocq_certified_main_extension_result_v3',
        'status': 'certified_main_extension_recursive_kernel_check_passed', 'driver_sha256': PRODUCER_SHA,
        'issuer_sha256': ISSUER_SHA, 'origin_certificate_sha256': anchors['certificate']['sha256'],
        'commands': commands, 'resource_contract': resource_contract(), 'usable_as_origin': False,
        'targets': targets, 'source_modules': len(order), 'reused_modules': len(reused), 'compiled_modules': len(compiled),
        'recursive_kernel_checked': True, 'assumption_categories': summary, 'kernel_receipt': kernel,
        'identity_sha256': anchors['identity']['sha256'], 'request_sha256': anchors['request']['sha256'],
        'plan_sha256': request['plan_sha256'], 'source_pins_sha256': request['source_pins_sha256'],
        'origin_index_sha256': index_sha,
        'scope': 'one-generation certified Main extension execution only; independent correspondence acceptance remains required', **FLAGS}
    issuer.exact(result, expected_result, 'strict completed result/commands/counts')
    return {'origin': origin, 'result': expected_result, 'policies': policies}

def verify_completed(result_path, result_sha256, identity_sha256, request_sha256, prefix,
                     certificate, certificate_sha256, launch, launch_sha256, source_review, source_review_sha256):
    """Read only. Caller supplies every digest independently; no discovery mode."""
    anchors = {key: reference(path, digest) for key, path, digest in (
        ('result', result_path, result_sha256), ('identity', Path(result_path).parent / 'identity.json', identity_sha256),
        ('request', Path(result_path).parent / 'request.json', request_sha256), ('certificate', certificate, certificate_sha256),
        ('launch', launch, launch_sha256), ('source_review', source_review, source_review_sha256))}
    code_guard()
    audit = Observation()
    prefix = audit.bind(prefix)
    issuer.supported_prefix_topology(prefix)
    for name, digest in PINNED.items():
        audit.remember(CLOUD / name, digest, True)
    audit.remember(__file__, SELF_SHA, True)
    first = reconstruct(audit, anchors, prefix)
    audit.recheck()
    second = reconstruct(audit, anchors, prefix)
    issuer.exact(second, first, 'complete second pass without baseline substitution')
    library = first['origin']['payload']['library_sha256']
    issuer.supported_prefix_topology(prefix, library)
    if ext.fresh.libraries(prefix) != library:
        fail('complete toolchain inventory changed after second pass')
    code_guard()
    audit.recheck()
    # No provenance/code/hash/identity callback follows the final anchored scan.
    issuer.supported_prefix_topology(prefix, library)
    return {'schema': 'rocq_certified_main_completed_readonly_review_v3', 'status': 'execution_evidence_verified',
        'verifier_sha256': SELF_SHA, 'helpers': PINNED, 'anchors': anchors, 'prefix': str(prefix),
        'build': str(Path(anchors['result']['path']).parent), 'result': first['result'],
        'resource_policies': first['policies'], 'origin_certificate': first['origin'],
        'metadata_sha256': audit.metadata, 'artifact_sha256': audit.artifacts, 'path_bindings': audit.bindings,
        'exclusive_file_identities': audit.owned, 'outer_process_exit_status': None,
        'compiler_or_kernel_executed': False, 'usable_as_origin': False, **FLAGS,
        'scope': 'two finite read-only observations of completed extension execution; no atomic snapshot, new origin, outer-exit attestation or mathematical correspondence acceptance'}

def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name in ('result', 'prefix', 'certificate', 'launch', 'source-review'):
        parser.add_argument('--' + name, type=Path, required=True)
    for name in ('result', 'identity', 'request', 'certificate', 'launch', 'source-review'):
        parser.add_argument('--' + name + '-sha256', required=True)
    flags = [item for item in sys.argv[1:] if item.startswith('--')]
    if len(flags) != len(set(flags)):
        parser.error('duplicate auditor option')
    args = parser.parse_args()
    print(json.dumps(verify_completed(args.result, args.result_sha256, args.identity_sha256, args.request_sha256,
        args.prefix, args.certificate, args.certificate_sha256, args.launch, args.launch_sha256,
        args.source_review, args.source_review_sha256), sort_keys=True, indent=2, allow_nan=False))

if __name__ == '__main__':
    main()
