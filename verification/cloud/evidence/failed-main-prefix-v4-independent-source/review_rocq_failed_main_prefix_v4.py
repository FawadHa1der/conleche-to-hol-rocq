#!/usr/bin/env python3
"""Read-only completed NEW failed-Main-prefix kernel certificate audit.

Never executes preparation, producer entrypoints, proof tools, writes or locks.
Original outer exit1 remains failure provenance; new outer observations stay
separate. The report is not a future reuse authorization or correspondence.
"""
import sys
sys.dont_write_bytecode = True
import argparse
import hashlib
import json
from pathlib import Path

CLOUD = Path(__file__).resolve().parent
COMMON_SHA = 'e29444b642f49d15ecfc71e6d59ec28da6a77dad09b7bffb362c5f870d8d0b71'
PRODUCER_SHA = '376c8d0a735f6815c970611c8229c7d079b71dad87c886d8de5cd5815c4275c6'
def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()
SELF_SHA = sha(__file__)
for name, digest in (('rocq_failed_main_prefix_common_v4.py', COMMON_SHA), ('rocq_failed_main_prefix_v4.py', PRODUCER_SHA)):
    if sha(CLOUD / name) != digest:
        raise RuntimeError('pinned failed-prefix completed-review source changed: ' + name)
if str(CLOUD) not in sys.path:
    sys.path.insert(0, str(CLOUD))
import rocq_failed_main_prefix_common_v4 as common

def code_guard():
    for name, digest in ((Path(__file__).name, SELF_SHA), ('rocq_failed_main_prefix_common_v4.py', COMMON_SHA), ('rocq_failed_main_prefix_v4.py', PRODUCER_SHA)):
        if sha(CLOUD / name) != digest:
            common.fail('completed failed-prefix review source changed: ' + name)
    common.code_guard()

def final_generation_inventory(audit, build, prepared):
    names = set(common.CONTROL_NAMES) | {'failed-main-prefix-result.json', 'copies', 'origin-evidence',
            'runtime-home', 'runtime-tmp', 'evidence', 'environment-applications', 'environment-results'}
    names |= {name + suffix for name in prepared['info']['modules'] for suffix in ('.v', '.vo')}
    if {p.name for p in build.iterdir()} != names:
        common.fail('exact completed generation top-level inventory differs')
    audit.topology(build)
    for path in build.rglob('*'):
        if path.is_file():
            common.owned(path, audit)
    for directory in ('runtime-home', 'runtime-tmp'):
        audit.files(build / directory, '*', [])

def verify_completed(result_path, result_sha, request_sha, preflight_sha):
    for digest in (result_sha, request_sha, preflight_sha):
        common.anchor(digest)
    code_guard()
    audit = common.Audit()
    result_path = audit.bind(result_path)
    common.owned(result_path, audit)
    if result_path.name != 'failed-main-prefix-result.json':
        common.fail('only separately named completed failed-prefix result supported')
    build = result_path.parent
    result = audit.json(result_path, result_sha)
    common.flags(result)
    before, first = common.verify_prepared(build, request_sha, preflight_sha, PRODUCER_SHA)
    common.merge_audit(audit, first)
    summary = common.verify_commands(before, request_sha, preflight_sha, result.get('commands'), audit)
    expected = {'schema': 'rocq_failed_main_prefix_kernel_result_v4', 'status': 'new_closed_prefix_recursive_kernel_passed',
                'producer_sha256': PRODUCER_SHA, 'common_sha256': COMMON_SHA,
                'request_sha256': request_sha, 'preflight_sha256': preflight_sha,
                'commands': result['commands'], 'boundary': before['info']['boundary'],
                'module_count': len(before['info']['modules']), 'assumption_categories': summary['assumption_categories'],
                'coqdep_sort_order': summary['coqdep_sort_order'],
                'recursive_kernel_checked': True, 'environment_sha256': before['request']['environment_sha256'], **common.FLAGS}
    common.exact(result, expected, 'entire completed failed-prefix kernel result')
    final_generation_inventory(audit, build, before)
    after, second = common.verify_prepared(build, request_sha, preflight_sha, PRODUCER_SHA)
    common.exact(after, before, 'two-pass complete prepared origin and copied evidence')
    common.merge_audit(audit, second)
    # Reconstruct the new raw receipt union again; retain it through reporting.
    common.exact(common.verify_commands(after, request_sha, preflight_sha, result['commands'], audit), summary, 'terminal whole kernel summary')
    kernel = result['commands'][-1]
    receipt = audit.json(kernel['receipt'], kernel['receipt_sha256'])
    info = before['info']
    code_guard()
    for name, digest in ((Path(__file__).name, SELF_SHA), ('rocq_failed_main_prefix_common_v4.py', COMMON_SHA), ('rocq_failed_main_prefix_v4.py', PRODUCER_SHA)):
        audit.remember(CLOUD / name, digest, True)
    audit.recheck()
    common.issuer.supported_prefix_topology(Path(info['prefix']), info['library_sha256'])
    return {'schema': 'rocq_failed_main_prefix_completed_review_v4', 'status': 'execution_evidence_verified',
            'verifier_sha256': SELF_SHA, 'producer_sha256': PRODUCER_SHA, 'common_sha256': COMMON_SHA,
            'build': str(build), 'prefix': info['prefix'],
            'anchors': {'result_sha256': result_sha, 'request_sha256': request_sha, 'preflight_sha256': preflight_sha,
                        'origin_spec_sha256': before['request']['origin_spec']['sha256']},
            'boundary': info['boundary'], 'module_count': len(info['modules']),
            'historical_kinds': {kind: sum(row['kind'] == kind for row in info['modules'].values()) for kind in ('compiled', 'reused_partial_certificate')},
            'commands': result['commands'], 'kernel_assumption_categories': summary['assumption_categories'],
            'coqdep_sort_order': summary['coqdep_sort_order'],
            'kernel_receipt': kernel, 'kernel_leader': receipt.get('leader'),
            'old_outer_exit_code': 1, 'new_outer_exit_code': None, 'new_post_exit_group_observation': None,
            'resource_policies': {role: common.command_spec(role, before)[2] for role in common.ROLES},
            'inherited_resource_policy_limit': 'Original fresh-generation policies are validated against their pinned historical requests; no independent ancestor authorization is invented.',
            'runtime_environment_sha256': before['request']['environment_sha256'],
            'runtime_evidence_limit': 'Pinned dedicated producer source-enforcement plus input/application/receipt links; legacy runner has no OS environment attestation field.',
            'metadata_sha256': dict(audit.metadata), 'artifact_sha256': dict(audit.artifacts), 'path_bindings': dict(audit.bindings),
            'private_runtime_directory_bindings': dict(audit.private_directories),
            'all_original_generations_required': True, 'finite_observation_not_atomic_snapshot': True,
            'scope': 'NEW recursive kernel certification of copied closed prefix only; original Main remains failed, unfinished suffix excluded, source correspondence and any future reuse authorization separate.', **common.FLAGS}

def main_entry():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--result', type=Path, required=True)
    parser.add_argument('--result-sha256', required=True)
    parser.add_argument('--request-sha256', required=True)
    parser.add_argument('--preflight-sha256', required=True)
    args = parser.parse_args()
    print(json.dumps(verify_completed(args.result, args.result_sha256, args.request_sha256, args.preflight_sha256), sort_keys=True))

if __name__ == '__main__':
    main_entry()
