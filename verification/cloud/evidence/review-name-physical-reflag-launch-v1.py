#!/usr/bin/env python3
"""Independent read-only launch-metadata review; never launch proof tools."""
import argparse
import ast
from datetime import datetime, timezone
import fcntl
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[3]
CLOUD = ROOT / 'verification/cloud'
CANDIDATE = CLOUD / 'name-physical-reflag-launch-candidate-v1.json'
MANIFEST = CLOUD / 'evidence/name-physical-reflag-launch-source-v1/manifest.json'
OUT = CLOUD / 'name-physical-reflag-launch-independent-review-v1.json'
observed = {}

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def blocked(*args, **kwargs):
    raise RuntimeError('proof process, proof driver, origin audit or lock forbidden in this metadata review')

def sha(path):
    with Path(path).open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()

def remember(path, expected=None):
    path = Path(path)
    need(path.is_file(), 'input missing: ' + str(path))
    digest = sha(path)
    if expected is not None:
        need(digest == expected, 'input changed: ' + str(path))
    row = {'sha256': digest, 'resolved': str(path.resolve(strict=True)), 'symlink': path.is_symlink()}
    if str(path) in observed:
        need(observed[str(path)] == row, 'input binding changed')
    observed[str(path)] = row
    return digest

def read(path):
    def pairs(items):
        result = {}
        for key, value in items:
            need(key not in result, 'duplicate JSON key')
            result[key] = value
        return result
    remember(path)
    return json.loads(Path(path).read_text(), object_pairs_hook=pairs,
                      parse_constant=lambda x: blocked('nonfinite JSON'))

def main():
    subprocess.Popen = blocked
    fcntl.flock = blocked
    remember(CANDIDATE, '2ccdfedfae21803113e5e1efe9abfd60a8a85709d815b3f3d84ef3f5c5188b96')
    remember(MANIFEST, '51a8cc849234e1b8e6a6528d855089d36a078c3c3c358d780a80eeeccc03c85f')
    candidate, manifest = read(CANDIDATE), read(MANIFEST)
    for name, digest in manifest['files'].items():
        remember(ROOT / name, digest)
    for name, digest in candidate['reviewed_controls_sha256'].items():
        remember(name, digest)
    for key in ['execution_authorization', 'ready', 'actual_job_started', 'proof_acceptance',
                'full_port_complete', 'proof_tools_executed', 'proof_lock_acquired']:
        need(candidate[key] is False, 'candidate claims execution or acceptance')
    argv = candidate['command_argv']
    need(argv[:2] == ['python3', str(CLOUD / 'rocq_extend_partial_v3.py')], 'wrong interpreter token or producer')
    need(candidate['driver_sha256'] == '0e7ad07f9dd7793d0dafed45026bcf71df2aff287386f9954a8e5a60d3590417', 'wrong producer digest')
    need(candidate['cwd'] == str(ROOT), 'wrong working directory')
    sys.path.insert(0, str(CLOUD))
    import review_rocq_extension_v3 as review
    import rocq_dependencies as deps
    import linux_job
    linux_job.run = blocked
    producer = review.partial
    for module in [review, producer, review.full, producer.partial, review.full.fresh]:
        module.main = blocked
    producer.verify_origin = blocked
    producer.partial.verify_certificate = blocked
    review.full.execute = blocked
    parsed = review.parse_launch_argv(argv, True)
    producer_main = next(n for n in ast.parse((CLOUD / 'rocq_extend_partial_v3.py').read_text()).body
                         if isinstance(n, ast.FunctionDef) and n.name == 'main')
    nodes = []
    for node in producer_main.body:
        if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'args' for t in node.targets):
            break
        nodes.append(node)
    scope = {'argparse': argparse, 'Path': Path, '__doc__': producer.__doc__}
    exec(compile(ast.Module(body=nodes, type_ignores=[]), '<frozen-argparse-only>', 'exec'), scope)
    args = scope['parser'].parse_args(argv[2:])
    request = {key: str(value) if isinstance(value, Path) else [str(p) for p in value] if isinstance(value, list) else value
               for key, value in vars(args).items()}
    request['resource_contract'] = producer.resource_contract()
    need(parsed == request == candidate['outer_request_expected'], 'pure parser/request mismatch')
    expected_path = ROOT / candidate['outer_request_expected_file']
    encoded = (json.dumps(request, indent=2, sort_keys=True) + '\n').encode()
    need(expected_path.read_bytes() == encoded, 'expected request bytes differ')
    remember(expected_path, '83de3cab465599e3319eaeef1fa805a21e92556fb1daaf623167db1836edf951')
    need(candidate['outer_request_expected_sha256'] == sha(expected_path), 'request SHA does not match')
    fixed = {'compile_seconds': 300, 'compile_rss_gib': 4, 'audit_seconds': 3600, 'audit_rss_gib': 4, 'reserve_gib': 7}
    need(producer.PROFILE == fixed and all(type(request[k]) is float and request[k] == v for k, v in fixed.items()), 'resource profile changed')
    need(request['source_root'] == ['/workspace/.proof-native/linux-generated'], 'source roots changed')
    need(request['prefix'] == '/workspace/.proof-native/opam/conleche-linux', 'selected prefix changed')
    build = Path(request['build'])
    need(str(build) == '/workspace/.proof-native/linux-name-promotion-reflag-v1' and not build.exists() and not build.is_symlink(), 'fresh build not absent')
    origin = Path('/workspace/.proof-native/linux-push-writer-partial583-v1')
    need(request['partial_result'] == str(origin / 'partial-result.json'), 'not original partial583 origin')
    need(request['partial_result_sha256'] == candidate['partial_certificate_sha256'] == '66f46c735d8d13b1565851f8d26a5ce6fa25e976f2dcf450d5b5e37cc2102ec3', 'certificate anchor differs')
    certificate, info = read(origin / 'partial-result.json'), read(origin / 'origin-info.json')
    need(certificate['schema'] == 'rocq_partial_certificate_v1' and certificate['status'] == 'partial_recursive_kernel_certification_passed'
         and certificate['source_modules'] == 583 and certificate['recursive_kernel_checked'] is True
         and certificate['proof_acceptance'] is False and certificate['full_port_complete'] is False, 'wrong certificate scope')
    plan, pins = read(request['plan']), read(request['source_pins'])
    need(candidate['plan_sha256'] == remember(request['plan']) == '5478c9e4ee053625b71e2ca53aaf8c35e3abe597cc05b07625f671c9a485ce78', 'plan anchor differs')
    need(candidate['source_pins_sha256'] == remember(request['source_pins']) == '33f4cd56ae3b5cccc179ef02eb81475cff35b022c729ec593716c8e669d35668', 'pins anchor differs')
    targets = ['AguaLArenaNameStringPromotionBracket', 'AguaLArenaNameStringPromotionPreparation', 'AguaLArenaStoreReflag', 'AguaLArenaNameReflag']
    need(plan['targets'] == candidate['targets'] == targets, 'target scope differs')
    need(len(plan['order']) == len(set(plan['order'])) == len(plan['modules']) == len(pins) == 628, 'incomplete map')
    need(set(plan['order']) == set(plan['modules']) == set(pins), 'incomplete module set')
    need(sum(len(row['imports']) for row in plan['modules'].values()) == candidate['import_edges'] == 5776, 'edge count differs')
    seen, reusable = set(), set()
    for name in plan['order']:
        row = plan['modules'][name]
        source = ROOT / row['path']
        need(source.resolve(strict=True).is_relative_to(ROOT / 'rocq') or source.resolve(strict=True).is_relative_to('/workspace/.proof-native/linux-generated'), 'unexpected source root')
        remember(source, row['sha256'])
        need(pins[name] == row['sha256'] and deps.imports(source) == row['imports'], 'source hash/import differs')
        need(set(row['imports']) <= seen, 'non-topological plan')
        seen.add(name)
        previous = info['modules'].get(name)
        if previous and previous['source_sha256'] == row['sha256'] and set(previous['imports']) == set(row['imports']) and set(row['imports']) <= reusable:
            reusable.add(name)
    reachable = set()
    pending = list(targets)
    while pending:
        name = pending.pop()
        if name not in reachable:
            reachable.add(name)
            pending.extend(plan['modules'][name]['imports'])
    need(reachable == seen, 'extraneous or missing dependency module')
    fresh = [name for name in plan['order'] if name not in reusable]
    need(len(reusable) == candidate['expected_reuse'] == 577 and len(fresh) == candidate['expected_compile'] == 51, 'reuse split differs')
    need(sorted(reusable) == candidate['source_topology_reuse_candidates'] and fresh == candidate['fresh_compile_in_order'], 'reuse/fresh list differs')
    for name in sorted(reusable):
        old = info['modules'][name]
        for suffix, key in [('.v', 'source_sha256'), ('.vo', 'object_sha256')]:
            remember(origin / (name + suffix), old[key])
    for name in fresh:
        need(producer.compile_policy(name, pins[name]) == producer.runner_policy(300, 4 * linux_job.GIB), 'fresh compile has different policy')
    need(candidate['fresh_compile_policy'] == producer.runner_policy(300, 4 * linux_job.GIB)
         and candidate['kernel_policy'] == producer.runner_policy(3600, 4 * linux_job.GIB)
         and candidate['resource_contract'] == request['resource_contract']
         and candidate['expected_recursive_kernel_modules'] == 628, 'policy or kernel scope changed')
    inventories = {}
    for filename in ['verified-current-source-hashes.json', 'verified-origin-source-object-hashes.json', 'preserved-prior-plans-and-launches.json']:
        path = MANIFEST.parent / filename
        rows = read(path)
        for name, digest in rows.items():
            remember(name, digest)
        inventories[filename] = len(rows)
    python = candidate['python']
    need(shutil.which('python3') == python['which_path'] and str(Path(python['which_path']).resolve(strict=True)) == python['resolved_path'], 'python resolution differs')
    remember(python['resolved_path'], python['sha256'])
    for path, expected in list(observed.items()):
        need(sha(path) == expected['sha256'] and str(Path(path).resolve(strict=True)) == expected['resolved']
             and Path(path).is_symlink() == expected['symlink'], 'bound metadata changed during review')
    need(not build.exists() and not build.is_symlink(), 'build appeared during review')
    report = {
        'schema': 'name_physical_reflag_launch_independent_review_v1',
        'recorded_utc': datetime.now(timezone.utc).isoformat(), 'reviewer': '/root/obligation_audit/store_reflag',
        'status': 'narrow_launch_metadata_review_passed_no_execution', 'source_review_pass': True,
        'candidate_sha256': sha(CANDIDATE), 'manifest_sha256': sha(MANIFEST), 'review_script_sha256': sha(__file__),
        'expected_request_sha256': sha(expected_path), 'driver_sha256': candidate['driver_sha256'],
        'plan_sha256': candidate['plan_sha256'], 'pins_sha256': candidate['source_pins_sha256'],
        'partial_certificate_sha256': candidate['partial_certificate_sha256'], 'origin_info_sha256': candidate['origin_info_sha256'],
        'checks': {'all_manifest_and_control_hashes': True, 'literal_python3_resolution_and_binary': True,
                   'frozen35c_parser': True, 'independent_frozen_producer_argparse': True,
                   'exact_expected_request_bytes': True, 'source_hashes_pins_imports_topology_reachability': True,
                   'independent_source_dependency_reuse_calculation': True, 'original_reused_source_object_hashes': True,
                   'all_fresh_modules_use4GiB300s': True, 'whole628_kernel4GiB3600s': True,
                   'reserve7GiB_unchanged': True, 'fresh_destination_absent': True,
                   'prior_plans_and_launches_unchanged': True, 'all_candidate_false_flags': True,
                   'all_bound_hashes_and_resolutions_rechecked': True},
        'counts': {'modules': 628, 'edges': 5776, 'reused': 577, 'fresh_compiles': 51, 'recursive_kernel_modules': 628,
                   'original_reused_source_and_object_files': 1154, 'inventories': inventories, 'files_rehashed': len(observed)},
        'scope': 'Exact Fn1282 operational bracket/copy preparation plus full physical NameStores reflag transport, with both tables retained; no transient or full NWF restoration, typed persistent interner, physical scratch_reset, or native proof claim.',
        'limits': ['Metadata review only; this reviewer authored the generic StoreReflag source, so this record is not an independent mathematical rereview of that module.',
                   'No complete origin receipt/runtime audit was rerun; frozen producer must replay its full partial583 verifier before execution.',
                   'No actual request or completed result exists; frozen completed check_launch cannot run with its strict existing-build path requirement before launch. Its argv parser and required top-level identity anchors were checked.',
                   'Root must separately authorize the exact candidate, allocate the serial slot, enforce live resource admission, and later audit all copy/compile/dependency/kernel evidence.'],
        'proof_tools_executed': False, 'proof_lock_acquired': False, 'active_Main_artifacts_read': False,
        'execution_authorization': False, 'ready': False, 'proof_acceptance': False, 'full_port_complete': False,
    }
    with OUT.open('x') as f:
        json.dump(report, f, indent=2, sort_keys=True)
        f.write('\n')
    print(json.dumps({'review_sha256': sha(OUT), 'candidate_sha256': sha(CANDIDATE), 'files_rehashed': len(observed), 'status': report['status']}, indent=2))

if __name__ == '__main__':
    main()
