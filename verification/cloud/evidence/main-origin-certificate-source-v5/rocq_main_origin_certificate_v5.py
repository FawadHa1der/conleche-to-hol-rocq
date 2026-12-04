#!/usr/bin/env python3
"""Version 5 one-generation Main reference certificate; never compiles or checks proofs.

Requires explicit independently reviewed anchors and a concrete separately
reviewed consumer. Old verifiers and their no-chaining contracts stay frozen.
"""
import sys
sys.dont_write_bytecode = True
import argparse
import datetime
import hashlib
import json
import os
import stat
from pathlib import Path

CLOUD = Path(__file__).resolve().parent
AUDITOR_SHA = '573652ed38905ccb81738244aac410e0e2ecffe7197f6281414ffb1d31becd44'

def sha(path):
    with Path(path).open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()

SELF_SHA = sha(__file__)
if sha(CLOUD / 'review_rocq_main_extension.py') != AUDITOR_SHA:
    raise RuntimeError('frozen Main auditor changed')
import review_rocq_main_extension as main_audit

SCHEMA = 'rocq_main_origin_certificate_v5'
REQUEST_SCHEMA = 'rocq_main_origin_certificate_request_v5'
CONSUMER_SOURCE = CLOUD / 'rocq_extend_main_certified_v3.py'
FLAGS = {'proof_acceptance': False, 'full_port_complete': False}
REF_KEYS = {'result', 'identity', 'request', 'audit', 'acceptance', 'terminal', 'launch',
            'consumer_source', 'consumer_review'}
ISSUER = {'path': str(Path(__file__).resolve()), 'sha256': SELF_SHA}

def fail(message):
    raise RuntimeError(message)

def code_guard():
    if sha(__file__) != SELF_SHA or sha(CLOUD / 'review_rocq_main_extension.py') != AUDITOR_SHA:
        fail('certificate issuer or frozen auditor changed')
    main_audit.code_guard()

def supported_prefix_topology(prefix, expected_library_sha256=None):
    """Metadata-only guard for the frozen bin/lib rglob inventory domain.

    Prefix, ancestors and the bin/lib scan roots keep their existing alias
    semantics. Below those roots, a directory alias would hide descendants
    from the frozen inventory; refuse it rather than follow it. File aliases
    must resolve to regular files and remain subject to existing byte/path pins.
    An anchored inventory optionally supplies the exact final file membership;
    this metadata check never substitutes for existing byte identity checks.
    """
    prefix = Path(prefix)
    files = set()
    def visit(directory):
        for path in directory.iterdir():
            mode = path.lstat().st_mode
            if stat.S_ISDIR(mode):
                visit(path)
            elif stat.S_ISREG(mode):
                files.add(str(path.relative_to(prefix)))
            elif stat.S_ISLNK(mode):
                try:
                    target_mode = path.stat().st_mode
                except (OSError, RuntimeError):
                    fail('unsupported dangling/cyclic toolchain alias: ' + str(path))
                if stat.S_ISDIR(target_mode):
                    fail('unsupported nested toolchain directory alias: ' + str(path))
                if not stat.S_ISREG(target_mode):
                    fail('unsupported nonregular toolchain alias target: ' + str(path))
                files.add(str(path.relative_to(prefix)))
            else:
                fail('unsupported nonregular toolchain node: ' + str(path))
    for name in ('bin', 'lib'):
        root = Path(prefix) / name
        try:
            mode = root.stat().st_mode
        except (OSError, RuntimeError):
            fail('unsupported missing/cyclic toolchain scan root: ' + str(root))
        if not stat.S_ISDIR(mode):
            fail('toolchain scan root must resolve to a directory: ' + str(root))
        visit(root)
    if expected_library_sha256 is not None:
        if type(expected_library_sha256) is not dict or files != set(expected_library_sha256):
            fail('terminal toolchain file membership differs from anchored inventory')
    return files

def exact(row, expected, label):
    # JSON equality alone equates bool with int and ignores some type mistakes.
    if json.dumps(row, sort_keys=True, allow_nan=False) != json.dumps(expected, sort_keys=True, allow_nan=False):
        fail(label + ' differs from exact reconstructed record')

def keys(row, expected, label):
    if type(row) is not dict or set(row) != set(expected):
        fail(label + ' has unknown or missing fields')

def ref(row, audit):
    keys(row, {'path', 'sha256'}, 'explicit reference')
    main_audit.anchor(row['sha256'])
    if type(row['path']) is not str or not row['path'] or not Path(row['path']).is_absolute():
        fail('explicit absolute lexical path required')
    audit.remember(row['path'], row['sha256'], True)
    return Path(row['path'])

def record(row, audit):
    path = ref(row, audit)
    return audit.json(path, row['sha256'])

def utc(value):
    if type(value) is not str:
        fail('explicit UTC observation time required')
    try:
        parsed = datetime.datetime.fromisoformat(value.replace('Z', '+00:00'))
    except ValueError:
        fail('invalid observation time')
    if parsed.utcoffset() != datetime.timedelta(0):
        fail('UTC observation time required')
    return parsed

def owned_argv(argv, audit):
    if type(argv) is not list or len(argv) < 2 or not all(type(x) is str for x in argv):
        fail('literal Main launch argv required')
    if argv[0] not in ('python3', 'python') or audit.bind(argv[1]) != CLOUD / 'rocq_extend_main_partial.py':
        fail('launch must name the exact Main producer')
    allowed = main_audit.reviewed.PARTIAL_KEYS - {'resource_contract'}
    flags = {'--' + key.replace('_', '-'): key for key in allowed}
    parsed = {'source_root': [], **main_audit.partial.PROFILE}
    seen = set()
    if (len(argv) - 2) % 2:
        fail('launch option without a value')
    for offset in range(2, len(argv), 2):
        key = flags.get(argv[offset])
        if key is None or key in seen and key != 'source_root':
            fail('unknown or duplicate launch option')
        seen.add(key)
        value = argv[offset + 1]
        if key == 'source_root':
            parsed[key].append(value)
        else:
            parsed[key] = float(value) if key in main_audit.reviewed.NUMERIC else value
    parsed['resource_contract'] = main_audit.partial.resource_contract()
    return parsed

def absorb_report(audit, report):
    supported_prefix_topology(Path(report['prefix']))
    for path, binding in report['path_bindings'].items():
        audit.bind(path)
        exact(audit.binding(Path(path)), binding, 'Main observed lexical binding')
    audit.absorb({'metadata': report['metadata_sha256'], 'artifacts': report['artifact_sha256']})

def verify_request(request_path, request_sha):
    """Read-only full reconstruction. No live process probe or proof execution."""
    main_audit.anchor(request_sha)
    code_guard()
    audit = main_audit.Audit()
    audit.remember(__file__, SELF_SHA, True)
    request_path = Path(request_path).absolute()
    spec = audit.json(request_path, request_sha)
    keys(spec, {'schema', 'prefix', 'bindings', *FLAGS}, 'certificate request')
    main_audit.false_flags(spec)
    if spec['schema'] != REQUEST_SCHEMA:
        fail('unsupported certificate request schema')
    keys(spec['bindings'], REF_KEYS, 'certificate bindings')
    bindings = spec['bindings']
    prefix = main_audit.path_arg(spec['prefix'], audit)
    supported_prefix_topology(prefix)
    # Fail closed before origin traversal unless the selected concrete consumer
    # exists and carries a separately anchored, issuer-specific source review.
    consumer = ref(bindings['consumer_source'], audit)
    if consumer != CONSUMER_SOURCE or consumer.is_symlink() or consumer.resolve() != CONSUMER_SOURCE.resolve():
        fail('only the separately named concrete consumer is eligible')
    authorization = record(bindings['consumer_review'], audit)
    exact(authorization, {
        'schema': 'rocq_main_origin_consumer_authorization_v1',
        'status': 'source_reviewed_for_one_generation_origin', 'issuer': ISSUER,
        'consumer': bindings['consumer_source'], 'origin_schema': SCHEMA,
        'future_full_recursive_kernel_required': True, 'supports_origin_chaining': False,
        'supports_resume': False, 'supports_relocation': False, **FLAGS,
    }, 'consumer source authorization')
    result = record(bindings['result'], audit)
    identity = record(bindings['identity'], audit)
    request = record(bindings['request'], audit)
    build = audit.bind(bindings['result']['path']).parent
    if (audit.bind(bindings['identity']['path']) != build / 'identity.json' or
            audit.bind(bindings['request']['path']) != build / 'request.json'):
        fail('Main identity/request must belong to the selected generation')
    launch = record(bindings['launch'], audit)
    keys(launch, {'schema', 'status', 'command_argv', 'review_evidence', 'driver_sha256',
                  'plan_sha256', 'source_pins_sha256', 'partial_certificate_sha256',
                  'resource_contract', *FLAGS}, 'launch authorization')
    ref(launch['review_evidence'], audit)
    parsed = owned_argv(launch['command_argv'], audit)
    main_audit.validate_request(parsed, build, prefix, audit)
    exact(main_audit.reviewed.canonical_request(parsed),
          main_audit.reviewed.canonical_request(request), 'reviewed and actual Main launch')
    exact(launch, {'schema': 'rocq_main_origin_launch_authorization_v1', 'status': 'reviewed_main_launch',
        'command_argv': launch['command_argv'], 'review_evidence': launch['review_evidence'],
        'driver_sha256': main_audit.PRODUCER_SHA, 'plan_sha256': identity['plan_sha256'],
        'source_pins_sha256': identity['source_pins_sha256'],
        'partial_certificate_sha256': identity['partial_certificate_sha256'],
        'resource_contract': main_audit.partial.resource_contract(), **FLAGS}, 'launch authorization')
    terminal = record(bindings['terminal'], audit)
    keys(terminal, {'schema', 'status', 'process_handle', 'exit_code', 'child_group_absent',
                    'command_argv', 'main_bindings', 'outer_log', 'collection_evidence',
                    'source_plan_sha256', 'source_pins_sha256', 'targets', 'kernel_receipt',
                    'auditor_sha256', 'collected_utc', 'child_group_observation', *FLAGS}, 'terminal record')
    if type(terminal['process_handle']) is not str or not terminal['process_handle'].strip():
        fail('explicit collected process handle required')
    ref(terminal['outer_log'], audit)
    ref(terminal['collection_evidence'], audit)
    main_bindings = {key: bindings[key] for key in ('result', 'identity', 'request', 'audit', 'launch')}
    endpoint = {'source_plan_sha256': identity['plan_sha256'],
                'source_pins_sha256': identity['source_pins_sha256'], 'targets': result['targets'],
                'kernel_receipt': result['kernel_receipt'], 'auditor_sha256': AUDITOR_SHA}
    kernel_ref = result['kernel_receipt']
    kernel = audit.json(kernel_ref['receipt'], kernel_ref['receipt_sha256'])
    leader = kernel['leader']
    leader_id = {key: leader[key] for key in ('pid', 'pgrp', 'start_ticks')}
    if (any(type(value) is not int or value <= 0 for value in leader_id.values()) or
            leader_id['pid'] != leader_id['pgrp']):
        fail('actual kernel receipt leader identity required')
    observation = record(terminal['child_group_observation'], audit)
    ref(observation['observation_evidence'], audit)
    if not utc(kernel['finished_utc']) <= utc(terminal['collected_utc']) <= utc(observation['observed_utc']):
        fail('kernel/group observation must follow actual outer collection')
    exact(observation, {'schema': 'rocq_main_kernel_group_observation_v1',
        'status': 'observed_absent_after_outer_collection', 'kernel_receipt': kernel_ref,
        'leader_identity': leader_id, 'collection_evidence': terminal['collection_evidence'],
        'outer_collected_utc': terminal['collected_utc'], 'observed_utc': observation['observed_utc'],
        'matching_leader_present': False, 'observed_group_members': [],
        'observation_evidence': observation['observation_evidence'], **FLAGS}, 'post-terminal kernel group observation')
    exact(terminal, {'schema': 'rocq_main_origin_terminal_v1', 'status': 'outer_exit_collected',
        'process_handle': terminal['process_handle'], 'exit_code': 0, 'child_group_absent': True,
        'command_argv': launch['command_argv'], 'main_bindings': main_bindings,
        'outer_log': terminal['outer_log'], 'collection_evidence': terminal['collection_evidence'],
        'collected_utc': terminal['collected_utc'], 'child_group_observation': terminal['child_group_observation'],
        **endpoint, **FLAGS}, 'terminal record')
    saved_report = record(bindings['audit'], audit)
    accepted = record(bindings['acceptance'], audit)
    scope = accepted.get('correspondence_scope')
    keys(scope, {'review_evidence', 'accepted_claims', 'open_obligations'}, 'bounded correspondence scope')
    ref(scope['review_evidence'], audit)
    for key in ('accepted_claims', 'open_obligations'):
        if (type(scope[key]) is not list or not scope[key] or
                any(type(item) is not str or not item.strip() for item in scope[key]) or
                len(set(scope[key])) != len(scope[key])):
            fail('nonempty distinct bounded correspondence statements required')
    # These are independent coordinator attestations, not an inference from a
    # process-shaped JSON record; the explicit external anchors are mandatory.
    exact(accepted, {'schema': 'rocq_main_bounded_acceptance_v1',
        'status': 'bounded_source_and_execution_accepted',
        'bindings': {key: bindings[key] for key in ('result', 'identity', 'request', 'audit', 'terminal', 'launch')},
        **endpoint, 'source_modules': result['source_modules'], 'correspondence_scope': scope,
        'scope': 'exact_main_generation_only_no_full_port_claim', **FLAGS}, 'bounded acceptance')
    args = (Path(bindings['result']['path']), bindings['result']['sha256'],
            bindings['identity']['sha256'], bindings['request']['sha256'], prefix)
    report = main_audit.verify_completed_main_extension(*args)
    exact(saved_report, report, 'independently anchored Main audit')
    absorb_report(audit, report)
    plan = audit.json(build / 'source-plan.json', identity['plan_sha256'])
    order, entries, targets = main_audit.full.validate_plan(plan)
    modules = {}
    for name in order:
        marker_path = build / 'compiled' / (name + '.json')
        marker = audit.json(marker_path)
        row = {'source_sha256': entries[name]['sha256'], 'object_sha256': marker['object_sha256'],
            'imports': entries[name]['imports'], 'source': str(build / (name + '.v')),
            'object': str(build / (name + '.vo')),
            'main_marker': {'path': str(marker_path), 'sha256': sha(marker_path)},
            'main_prerequisites': marker['dependencies']}
        if marker['kind'] == 'compiled':
            row.update(kind='main_compiled', ultimate_compile_receipt={
                key: marker[key] for key in ('receipt', 'receipt_sha256')},
                compile_resource_policy=marker['resource_policy'])
        elif marker['kind'] == 'reused_partial_certificate':
            copied = audit.json(marker['copy_receipt'], marker['copy_receipt_sha256'])
            row.update(kind='original_compiled_partial_then_main_copied',
                main_copy={'path': marker['copy_receipt'], 'sha256': marker['copy_receipt_sha256']},
                complete_main_copy_record=copied)
        else:
            fail('unsupported compiler/copy lineage kind')
        modules[name] = row
    # A second complete audited reconstruction preserves all ultimate chains;
    # no digest-only shortcut or mutable one-time baseline is substituted.
    supported_prefix_topology(prefix)
    exact(main_audit.verify_completed_main_extension(*args), report, 'second complete Main pass')
    supported_prefix_topology(prefix)
    audit.recheck()
    code_guard()
    audit.check_bindings()
    payload = {'schema': 'verified_one_generation_main_origin_payload_v1',
        'build': str(build), 'prefix': str(prefix), 'plan': plan, 'modules': modules,
        'runtime': identity['runtime'], 'tool_sha256': identity['tool_sha256'],
        'library_sha256': identity['library_sha256'], 'kernel_receipt': result['kernel_receipt'],
        'assumption_categories': result['assumption_categories'],
        'resource_contract': main_audit.partial.resource_contract(),
        'inherited_resource_policies': report['inherited_resource_policies'],
        'inherited_policy_scope': report['inherited_policy_scope'],
        'metadata_sha256': audit.metadata, 'artifact_sha256': audit.artifacts,
        'path_bindings': audit.bindings, 'targets': targets,
        'consumer': bindings['consumer_source'], 'consumer_review': bindings['consumer_review'],
        'all_original_generations_required': True, 'future_full_recursive_kernel_required': True,
        'supports_origin_chaining': False, 'supports_resume': False, 'supports_relocation': False, **FLAGS}
    supported_prefix_topology(prefix, payload['library_sha256'])
    return spec, payload

def snapshots_for(payload, destination):
    return {path: {'snapshot': str(destination / 'snapshots' /
                (hashlib.sha256(path.encode()).hexdigest() + '-' + Path(path).name)), 'sha256': digest}
            for path, digest in sorted(payload['metadata_sha256'].items())}

def certificate_record(request_path, request_sha, payload, destination):
    return {'schema': SCHEMA, 'status': 'reference_certificate_not_new_kernel_execution',
        'issuer': ISSUER, 'main_auditor_sha256': AUDITOR_SHA,
        'request': {'path': str(Path(request_path).absolute()), 'sha256': request_sha},
        'payload': payload, 'snapshots': snapshots_for(payload, destination),
        'reuse_scope': 'only_the_explicit_reviewed_consumer_and_one_main_generation', **FLAGS}

def check_destination(destination, payload):
    destination = Path(destination).absolute()
    if destination.exists() or destination.is_symlink():
        fail('certificate destination must be new; no resume')
    for parent in destination.parents:
        if parent.is_symlink():
            fail('certificate destination ancestor alias is unsupported')
    if destination.resolve() != destination:
        fail('noncanonical certificate destination')
    protected = [Path(payload['build']), Path(payload['prefix'])]
    for path in payload['metadata_sha256']:
        if Path(path).name in ('identity.json', 'preflight.json'):
            protected.append(Path(path).parent)
    for path in protected:
        if destination.is_relative_to(path) or path.is_relative_to(destination):
            fail('certificate destination overlaps a required generation')
    for path in {**payload['metadata_sha256'], **payload['artifact_sha256']}:
        if Path(path).is_relative_to(destination):
            fail('certificate destination contains a required input')
    return destination

def durable_json(path, row):
    # Exclusive write; copying and file creation are the only issuer mutations.
    with path.open('x') as stream:
        stream.write(json.dumps(row, indent=2, sort_keys=True, allow_nan=False) + '\n')
        stream.flush()
        os.fsync(stream.fileno())
    path.chmod(0o444)
    fd = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)

def exclusive_file_identity(path):
    """Capture the regular single-link leaf without following a leaf alias."""
    row = Path(path).lstat()
    if not stat.S_ISREG(row.st_mode) or row.st_nlink != 1:
        fail('certificate/snapshot must remain an exclusive single-link regular file')
    return {'device': row.st_dev, 'inode': row.st_ino, 'mode': row.st_mode,
            'uid': row.st_uid, 'gid': row.st_gid, 'nlink': row.st_nlink,
            'size': row.st_size, 'mtime_ns': row.st_mtime_ns, 'ctime_ns': row.st_ctime_ns}

def issue(request_path, request_sha, destination):
    _, payload = verify_request(request_path, request_sha)
    destination = check_destination(destination, payload)
    destination.mkdir(parents=True, exist_ok=False)
    (destination / 'snapshots').mkdir()
    for source, row in snapshots_for(payload, destination).items():
        main_audit.full.copy_checked(source, Path(row['snapshot']), row['sha256'])
    _, after = verify_request(request_path, request_sha)
    exact(after, payload, 'origin after certificate evidence copies')
    record_value = certificate_record(request_path, request_sha, payload, destination)
    # Read every copied byte before the terminal certificate is written.
    for row in record_value['snapshots'].values():
        identity = exclusive_file_identity(row['snapshot'])
        if sha(row['snapshot']) != row['sha256']:
            fail('copied snapshot bytes or exclusive ownership differ')
        exact(exclusive_file_identity(row['snapshot']), identity, 'copied snapshot identity')
    path = destination / 'main-origin-certificate.json'
    durable_json(path, record_value)
    certificate_identity = exclusive_file_identity(path)
    certificate_sha = sha(path)
    verified = verify_certificate(path, certificate_sha)
    exact({'path': verified['certificate'], 'sha256': verified['certificate_sha256'],
           'identity': verified['certificate_identity']},
          {'path': str(path), 'sha256': certificate_sha, 'identity': certificate_identity},
          'validated certificate return anchor and identity')
    code_guard()
    if sha(path) != certificate_sha:
        fail('certificate changed after complete validation')
    exact(exclusive_file_identity(path), certificate_identity, 'certificate identity after validation')
    # Return only the anchor that the complete verifier actually checked.
    supported_prefix_topology(Path(payload['prefix']), payload['library_sha256'])
    return {'certificate': verified['certificate'],
            'certificate_sha256': verified['certificate_sha256'], **FLAGS}

def verify_certificate(path, expected_sha):
    """Read-only gate for the one explicitly reviewed future consumer."""
    main_audit.anchor(expected_sha)
    code_guard()
    audit = main_audit.Audit()
    lexical = Path(path).absolute()
    certificate_identity = exclusive_file_identity(lexical)
    path = audit.bind(lexical)
    if path.name != 'main-origin-certificate.json' or path != lexical:
        fail('explicit canonical certificate path required; no relocation')
    certificate = audit.json(path, expected_sha)
    keys(certificate, {'schema', 'status', 'issuer', 'main_auditor_sha256', 'request',
                       'payload', 'snapshots', 'reuse_scope', *FLAGS}, 'certificate')
    request_path = ref(certificate['request'], audit)
    _, payload = verify_request(request_path, certificate['request']['sha256'])
    exact(certificate, certificate_record(request_path, certificate['request']['sha256'], payload, path.parent),
          'complete certificate and persistent origin bindings')
    files = {str(path)}
    owned = {str(path): certificate_identity}
    for source, row in certificate['snapshots'].items():
        owned[row['snapshot']] = exclusive_file_identity(row['snapshot'])
        audit.remember(source, row['sha256'], True)
        audit.remember(row['snapshot'], row['sha256'], True)
        files.add(row['snapshot'])
    audit.tree(path.parent, files)
    if {str(p) for p in path.parent.rglob('*')} != files | {str(path.parent / 'snapshots')}:
        fail('certificate directory contains an unlisted entry')
    audit.topology(path.parent)
    # Recheck every origin binding and byte after the certificate/snapshot reads.
    for lexical_path, binding in payload['path_bindings'].items():
        audit.bind(lexical_path)
        exact(audit.binding(Path(lexical_path)), binding, 'persistent origin path binding')
    supported_prefix_topology(Path(payload['prefix']))
    audit.absorb({'metadata': payload['metadata_sha256'], 'artifacts': payload['artifact_sha256']})
    audit.recheck()
    supported_prefix_topology(Path(payload['prefix']))
    if main_audit.full.fresh.libraries(Path(payload['prefix'])) != payload['library_sha256']:
        fail('complete toolchain changed after certificate verification')
    supported_prefix_topology(Path(payload['prefix']))
    code_guard()
    for owned_path, identity in owned.items():
        exact(exclusive_file_identity(owned_path), identity, 'final certificate/snapshot identity')
    audit.check_bindings()
    supported_prefix_topology(Path(payload['prefix']), payload['library_sha256'])
    return {'schema': 'verified_main_origin_certificate_v5', 'certificate': str(path),
        'certificate_sha256': expected_sha, 'certificate_identity': certificate_identity,
        'issuer_sha256': SELF_SHA, 'payload': payload,
        'metadata_sha256': audit.metadata, 'artifact_sha256': audit.artifacts,
        'path_bindings': audit.bindings, 'usable_only_by': payload['consumer'],
        'compiler_or_kernel_executed': False, **FLAGS}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='action', required=True)
    p = sub.add_parser('issue')
    p.add_argument('--request', type=Path, required=True)
    p.add_argument('--request-sha256', required=True)
    p.add_argument('--destination', type=Path, required=True)
    p = sub.add_parser('verify')
    p.add_argument('--certificate', type=Path, required=True)
    p.add_argument('--certificate-sha256', required=True)
    args = parser.parse_args()
    result = issue(args.request, args.request_sha256, args.destination) if args.action == 'issue' else \
        verify_certificate(args.certificate, args.certificate_sha256)
    print(json.dumps(result, indent=2, sort_keys=True, allow_nan=False))

if __name__ == '__main__':
    main()
