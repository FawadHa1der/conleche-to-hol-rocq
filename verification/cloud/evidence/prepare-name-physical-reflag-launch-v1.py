#!/usr/bin/env python3
"""Prepare the reviewed 628-source closure for root's future serial decision."""
import argparse
import ast
from datetime import datetime, timezone
import fcntl
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[3]
CLOUD = ROOT / 'verification/cloud'
DEST = CLOUD / 'evidence/name-physical-reflag-launch-source-v1'
BUILD = Path('/workspace/.proof-native/linux-name-promotion-reflag-v1')
PREFIX = Path('/workspace/.proof-native/opam/conleche-linux')
ORIGIN = Path('/workspace/.proof-native/linux-push-writer-partial583-v1')
PLAN = CLOUD / 'name-physical-reflag-linux-dependencies-v1.json'
PINS = CLOUD / 'name-physical-reflag-linux-source-pins-v1.json'
DRIVER = CLOUD / 'rocq_extend_partial_v3.py'
ANCHORS = {
    DRIVER: '0e7ad07f9dd7793d0dafed45026bcf71df2aff287386f9954a8e5a60d3590417',
    PLAN: '5478c9e4ee053625b71e2ca53aaf8c35e3abe597cc05b07625f671c9a485ce78',
    PINS: '33f4cd56ae3b5cccc179ef02eb81475cff35b022c729ec593716c8e669d35668',
    ORIGIN / 'partial-result.json': '66f46c735d8d13b1565851f8d26a5ce6fa25e976f2dcf450d5b5e37cc2102ec3',
    ORIGIN / 'origin-info.json': 'cce66a5a521788fa0922ac36d5a3d876024989561187b724c34d35a212f2223e',
    CLOUD / 'review_rocq_extension_v3.py': '35c6196546c0394ee37eb7136a9f73b9d28b31b411d77eb90c2d5aa242778281',
    CLOUD / 'evidence/partial583-independent-v1/actual-review-v1.json': '83513e12f0a1c6be369c5250eb8d4f07266a078b26bca1af81a158d1b24ed332',
    CLOUD / 'pool-alloc0-selector-repair-independent-source-review-v4.json': 'ccdd8f09e588652c43ed931758678dba9bd8751d304e6c1de6e7cc9e654c4690',
    CLOUD / 'name-string-promotion-bracket-independent-source-review-v1.json': 'ec848ba38f88444517eb218383210022ee190dc8525acc9d9442ee040b34eac4',
    CLOUD / 'name-physical-reflag-independent-source-review-v1.json': 'c37ebdf70a1057b95169a5ef35cf20b2f870eb04036406536fabcba482b145db',
}

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def sha(path):
    with Path(path).open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()

def read(path):
    return json.loads(Path(path).read_bytes())

def encoded(obj):
    return (json.dumps(obj, indent=2, sort_keys=True) + '\n').encode()

def write(path, obj):
    with Path(path).open('xb') as f:
        f.write(encoded(obj))

def blocked(*args, **kwargs):
    raise RuntimeError('process execution or proof-lock operation forbidden in source-only preparation')

def main():
    subprocess.Popen = blocked
    fcntl.flock = blocked
    for path, digest in ANCHORS.items():
        need(sha(path) == digest, 'pinned input changed: ' + str(path))
    need(not BUILD.exists() and not BUILD.is_symlink(), 'proposed fresh build already exists')
    need(PREFIX.is_dir(), 'selected prefix absent')
    sys.path.insert(0, str(CLOUD))
    import review_rocq_extension_v3 as reviewer
    import rocq_dependencies as deps
    import linux_job
    linux_job.run = blocked
    driver, extension = reviewer.partial, reviewer.full
    for module in (driver, extension, driver.partial, extension.fresh):
        module.main = blocked
    extension.execute = blocked
    driver.verify_origin = blocked
    driver.partial.verify_certificate = blocked
    controls = dict(ANCHORS)
    controls.update({CLOUD / name: digest for name, digest in extension.FROZEN.items()})
    controls.update({CLOUD / name: digest for name, digest in driver.PINNED.items()})
    controls[CLOUD / 'rocq_dependencies.py'] = 'e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c'
    for path, digest in controls.items():
        need(sha(path) == digest, 'control changed')
    preserved_paths = set()
    for pattern in ['pool-copy0-facts-*.json', 'pool-copy0-string-query-*.json',
                    'name-string-promotion-bracket-*.json', 'name-physical-reflag-*.json']:
        preserved_paths.update(CLOUD.glob(pattern))
    preserved = {str(p): sha(p) for p in sorted(preserved_paths)}
    plan, pins, info = read(PLAN), read(PINS), read(ORIGIN / 'origin-info.json')
    certificate = read(ORIGIN / 'partial-result.json')
    need(certificate['status'] == 'partial_recursive_kernel_certification_passed'
         and certificate['source_modules'] == 583 and certificate['proof_acceptance'] is False
         and certificate['full_port_complete'] is False, 'wrong original certificate')
    extension.validate_plan(plan)
    need(len(plan['modules']) == len(plan['order']) == len(pins) == 628, 'wrong source count')
    need(pins == {name: row['sha256'] for name, row in plan['modules'].items()}, 'incomplete source pins')
    need(deps.plan(plan['targets'], extra_roots=[Path('/workspace/.proof-native/linux-generated')]) == plan, 'current full source graph differs')
    source_paths = {}
    for name, row in plan['modules'].items():
        p = (ROOT / row['path']).resolve(strict=True)
        need(p.is_relative_to(ROOT / 'rocq') or p.is_relative_to('/workspace/.proof-native/linux-generated'), 'unexpected source root')
        need(sha(p) == row['sha256'] and deps.imports(p) == row['imports'], 'current source/import changed')
        source_paths[str(p)] = row['sha256']
    reused = extension.select_reuse(info['modules'], plan)
    fresh = [name for name in plan['order'] if name not in reused]
    need(len(reused) == 577 and len(fresh) == 51, 'unexpected source/dependency reuse split')
    origin_bytes = {}
    for name in sorted(reused):
        old = info['modules'][name]
        for suffix, key in [('.v', 'source_sha256'), ('.vo', 'object_sha256')]:
            path = ORIGIN / (name + suffix)
            need(sha(path) == old[key], 'original certified source/object changed')
            origin_bytes[str(path)] = old[key]
    argv = ['python3', str(DRIVER), '--partial-result', str(ORIGIN / 'partial-result.json'),
            '--partial-result-sha256', ANCHORS[ORIGIN / 'partial-result.json'], '--plan', str(PLAN),
            '--source-pins', str(PINS), '--source-root', '/workspace/.proof-native/linux-generated',
            '--prefix', str(PREFIX), '--build', str(BUILD)]
    for key, value in driver.PROFILE.items():
        argv += ['--' + key.replace('_', '-'), str(value)]
    parsed = reviewer.parse_launch_argv(argv, True)
    # Independently construct the actual producer's argparse object, stopping
    # before parse_args and never invoking its main/build/origin operations.
    main_ast = next(n for n in ast.parse(DRIVER.read_text()).body if isinstance(n, ast.FunctionDef) and n.name == 'main')
    parser_nodes = []
    for node in main_ast.body:
        if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'args' for t in node.targets):
            break
        parser_nodes.append(node)
    ns = {'argparse': argparse, 'Path': Path, '__doc__': driver.__doc__}
    exec(compile(ast.Module(body=parser_nodes, type_ignores=[]), '<frozen-producer-argparse-only>', 'exec'), ns)
    args = ns['parser'].parse_args(argv[2:])
    request = {key: str(value) if isinstance(value, Path) else [str(p) for p in value] if isinstance(value, list) else value
               for key, value in vars(args).items()}
    request['resource_contract'] = driver.resource_contract()
    need(parsed == request and all(type(request[k]) is float for k in reviewer.NUMERIC), 'producer/reviewer parser mismatch')
    need(driver.PROFILE == {'compile_seconds': 300, 'compile_rss_gib': 4, 'audit_seconds': 3600, 'audit_rss_gib': 4, 'reserve_gib': 7}, 'resource profile changed')
    policies = {name: driver.compile_policy(name, plan['modules'][name]['sha256']) for name in fresh}
    need(all(policy == driver.runner_policy(300, 4 * linux_job.GIB) for policy in policies.values()), 'unexpected pending-source special policy in this closure')
    python_which = shutil.which('python3')
    need(python_which is not None, 'python3 unavailable')
    python_path = Path(python_which).resolve(strict=True)
    python = {'command_token': 'python3', 'which_path': python_which, 'resolved_path': str(python_path), 'sha256': sha(python_path)}
    DEST.mkdir(exist_ok=False)
    request_path = DEST / 'expected-request.json'
    write(request_path, request)
    origin_path = DEST / 'verified-origin-source-object-hashes.json'
    write(origin_path, origin_bytes)
    preserved_path = DEST / 'preserved-prior-plans-and-launches.json'
    write(preserved_path, preserved)
    sources_path = DEST / 'verified-current-source-hashes.json'
    write(sources_path, source_paths)
    candidate = {
        'schema': 'name_physical_reflag_partial583_launch_candidate_v1',
        'status': 'concrete_source_only_candidate_for_root_review_no_execution',
        'recorded_utc': datetime.now(timezone.utc).isoformat(), 'cwd': str(ROOT), 'command_argv': argv, 'python': python,
        'driver_sha256': sha(DRIVER), 'plan_sha256': sha(PLAN), 'source_pins_sha256': sha(PINS),
        'partial_certificate_sha256': ANCHORS[ORIGIN / 'partial-result.json'],
        'origin_info_sha256': sha(ORIGIN / 'origin-info.json'),
        'original_partial583_independent_review_sha256': ANCHORS[CLOUD / 'evidence/partial583-independent-v1/actual-review-v1.json'],
        'resource_contract': request['resource_contract'], 'outer_request_expected': request,
        'outer_request_expected_sha256': sha(request_path), 'outer_request_expected_file': str(request_path.relative_to(ROOT)),
        'outer_request_serialization': 'Exact producer argparse types; UTF-8 json.dumps(indent=2, sort_keys=True) plus one newline.',
        'source_modules': 628, 'import_edges': 5776, 'expected_reuse': 577, 'expected_compile': 51,
        'expected_recursive_kernel_modules': 628, 'targets': plan['targets'],
        'source_topology_reuse_candidates': sorted(reused), 'fresh_compile_in_order': fresh,
        'fresh_compile_policy': driver.runner_policy(300, 4 * linux_job.GIB),
        'kernel_policy': driver.runner_policy(3600, 4 * linux_job.GIB),
        'launcher_environment': {'PYTHONDONTWRITEBYTECODE': '1'},
        'reviewed_controls_sha256': {str(p): h for p, h in controls.items()},
        'preparation_checks': {'frozen35c_parse_launch_argv_passed': True, 'independent_frozen_producer_argparse_matches': True,
                               'all628_current_sources_and_complete_import_graph_checked': True,
                               'reused577_original_source_and_object_bytes_checked': True,
                               'previous_plan_and_launch_bytes_unchanged': True, 'fresh_destination_absent': True,
                               'full_origin_receipt_chain_replayed_by_preparer': False,
                               'actual_request_or_completed_result_or_active_Main_read': False},
        'prelaunch_requirements': [
            'Root reviews and records the launch authorization, assigns the sole serial proof slot, and performs live admission.',
            'Recheck every pinned control and source, the original partial583 certificate, and absent build path.',
            'Recheck literal python3 PATH resolution, resolved interpreter and SHA; reject COQPATH/ROCQPATH/OCAMLPARAM/OCAMLRUNPARAM overrides.',
            'The frozen producer must replay its complete original partial583 certificate/runtime/receipt verifier; these source-only checks do not replace it.',
            'After execution, pin actual result/identity/request and verify exact expected request hash, all577 copies/all51 compiles, both dependency passes and whole628 recursive kernel.',
        ],
        'origin_scope': 'Only original certified partial583; no reuse from any failed or completed extension result.',
        'preparation_script_sha256': sha(__file__), 'proof_tools_executed': False, 'proof_lock_acquired': False,
        'actual_job_started': False, 'execution_authorization': False, 'ready': False,
        'proof_acceptance': False, 'full_port_complete': False,
    }
    path = CLOUD / 'name-physical-reflag-launch-candidate-v1.json'
    write(path, candidate)
    for p, h in {**{str(p): h for p, h in controls.items()}, **preserved, **source_paths, **origin_bytes}.items():
        need(sha(p) == h, 'bound bytes changed during preparation')
    need(not BUILD.exists() and not BUILD.is_symlink(), 'destination appeared during preparation')
    need(shutil.which('python3') == python_which and Path(python_which).resolve(strict=True) == python_path
         and sha(python_path) == python['sha256'], 'python changed during preparation')
    files = [Path(__file__), path, request_path, origin_path, preserved_path, sources_path]
    write(DEST / 'manifest.json', {'schema': 'name_physical_reflag_launch_source_freeze_v1',
                                 'files': {str(p.relative_to(ROOT)): sha(p) for p in files},
                                 'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False})
    print(json.dumps({'candidate_sha256': sha(path), 'expected_request_sha256': sha(request_path),
                      'manifest_sha256': sha(DEST / 'manifest.json'), 'source_modules': 628,
                      'expected_reuse': len(reused), 'expected_compile': len(fresh), 'build': str(BUILD)}, indent=2))

if __name__ == '__main__':
    main()
