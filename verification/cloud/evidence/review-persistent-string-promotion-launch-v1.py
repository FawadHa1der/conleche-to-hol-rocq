#!/usr/bin/env python3
"""Independent metadata/source-only review; never open live proof generations."""
import argparse
import ast
import copy
from datetime import datetime, timezone
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[3]
CLOUD = ROOT / 'verification/cloud'
FROZEN = CLOUD / 'evidence/persistent-string-promotion-launch-source-v1'
DEST = CLOUD / 'evidence/persistent-string-promotion-independent-launch-v1'
OUT = CLOUD / 'persistent-string-promotion-launch-independent-review-v1.json'
CANDIDATE = CLOUD / 'persistent-string-promotion-launch-candidate-v1.json'
ORIGIN = Path('/workspace/.proof-native/linux-push-writer-partial583-v1')
GENERATED = Path('/workspace/.proof-native/linux-generated')
PINS = {
    CANDIDATE: '30c42c69a7ebec8f1e9729b76659cdaccec104d6e58861968bacedf8ba133ebc',
    FROZEN / 'manifest.json': 'a04b0120b44e29cd75a0bbea6e987cc52b72123c6ad8415ec16d0eae54a41f6c',
    FROZEN / 'original583-reuse-derivation.json': '472bbad3938d03017855cc95e82065771d352f0dc071b39a7879cd3d24b6d1b2',
    FROZEN / 'expected-request.json': '507439305e12d7daffc10627d5e8971fd2bbef8edd0a15861c3bdd7924b77556',
    CLOUD / 'persistent-string-promotion-root-source-review-v1.json': '7f3d24b0af25a1b419276a43cc3af4654be3f98797aa597715efc7d86121e53a',
    CLOUD / 'evidence/partial583-independent-v1/actual-review-v1.json': '83513e12f0a1c6be369c5250eb8d4f07266a078b26bca1af81a158d1b24ed332',
    CLOUD / 'name-physical-reflag-launch-v2-original-anchor-addendum-v1.json': 'b10264082de4a1fb342c339511b0f70932fe37cca3bb8f63808a9f96240a1d72',
}


def need(ok, message):
    if not ok:
        raise RuntimeError(message)


def permitted(path):
    path = Path(path).absolute()
    need(path.is_relative_to(ROOT) or (path.is_relative_to(GENERATED) and path.suffix == '.v'),
         'read outside repository metadata/source or generated .v: ' + str(path))
    return path


def sha(path):
    with permitted(path).open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()


def read(path):
    return json.loads(permitted(path).read_bytes())


def encoded(row):
    return (json.dumps(row, indent=2, sort_keys=True) + '\n').encode()


def write(path, row):
    with Path(path).open('xb') as handle:
        handle.write(encoded(row))
        handle.flush()
        os.fsync(handle.fileno())


def blocked(*args, **kwargs):
    raise RuntimeError('proof command, kernel, native, origin verifier or proof lock forbidden')


def main():
    subprocess.Popen = blocked
    fcntl.flock = blocked
    # Prevent accidental live generation/toolchain reads by imported pure helpers.
    def audit_hook(event, args):
        if event == 'open' and isinstance(args[0], (str, bytes, os.PathLike)):
            p = Path(os.fsdecode(args[0])).absolute()
            if p.is_relative_to('/workspace/.proof-native'):
                need(p.is_relative_to(GENERATED) and p.suffix == '.v', 'forbidden live proof-path open: ' + str(p))
    sys.addaudithook(audit_hook)
    controls = {str(p): h for p, h in PINS.items()}
    for p, h in controls.items():
        need(sha(p) == h, 'review anchor changed')
    candidate, manifest = read(CANDIDATE), read(FROZEN / 'manifest.json')
    for relative, h in manifest['files'].items():
        path = (ROOT / relative).resolve(strict=True)
        need(path.is_relative_to(ROOT), 'freeze escaped repository')
        controls[str(path)] = h
    saved_controls = read(FROZEN / 'reviewed-controls-before.json')
    need(saved_controls == read(FROZEN / 'reviewed-controls-after.json') == candidate['reviewed_controls_sha256'], 'preparer control maps differ')
    for p, h in saved_controls.items():
        need(Path(p).is_relative_to(ROOT), 'unexpected live origin control')
        need(p not in controls or controls[p] == h, 'control hash conflict')
        controls[p] = h
    for p, h in controls.items():
        need(sha(p) == h, 'frozen control changed: ' + p)

    sys.path.insert(0, str(CLOUD))
    import review_rocq_extension_v3 as reviewed
    import rocq_dependencies as deps
    import linux_job
    linux_job.run = blocked
    driver, full = reviewed.partial, reviewed.full
    for module in (driver, full, driver.partial, full.fresh):
        module.main = blocked
    driver.verify_origin = blocked
    driver.partial.verify_certificate = blocked
    full.execute = blocked
    need(sha(CLOUD / 'rocq_extend_partial_v3.py') == candidate['driver_sha256'] == '0e7ad07f9dd7793d0dafed45026bcf71df2aff287386f9954a8e5a60d3590417', 'wrong producer')
    need(sha(CLOUD / 'review_rocq_extension_v3.py') == '35c6196546c0394ee37eb7136a9f73b9d28b31b411d77eb90c2d5aa242778281', 'wrong parser')

    plan = read(CLOUD / 'persistent-string-promotion-linux-dependencies-v1.json')
    pins = read(CLOUD / 'persistent-string-promotion-linux-source-pins-v1.json')
    prior_plan = read(CLOUD / 'name-physical-reflag-linux-dependencies-v2.json')
    prior = read(CLOUD / 'name-physical-reflag-launch-candidate-v2.json')
    full.validate_plan(plan)
    need(len(plan['order']) == len(plan['modules']) == len(pins) == plan['module_count'] == 694, 'wrong694 graph count')
    need(pins == {n: row['sha256'] for n, row in plan['modules'].items()}, 'incomplete694 source pins')
    need(candidate['plan_sha256'] == sha(CLOUD / 'persistent-string-promotion-linux-dependencies-v1.json')
         and candidate['source_pins_sha256'] == sha(CLOUD / 'persistent-string-promotion-linux-source-pins-v1.json'), 'candidate plan linkage')
    need(plan['order'][:628] == prior_plan['order']
         and all(plan['modules'][n] == row for n, row in prior_plan['modules'].items())
         and plan['targets'][:4] == prior_plan['targets'], 'old628 closure changed')
    need(plan['targets'] == candidate['targets'] and sum(len(x['imports']) for x in plan['modules'].values()) == 6675, 'target/edge mismatch')
    sources = {}
    for name in plan['order']:
        row = plan['modules'][name]
        path = (ROOT / row['path']).resolve(strict=True)
        permitted(path)
        need(path.suffix == '.v' and sha(path) == row['sha256'], 'source bytes differ')
        need(deps.imports(path) == row['imports'], 'source imports differ')
        sources[str(path)] = row['sha256']
    need(sources == read(FROZEN / 'current-source-hashes-before.json') == read(FROZEN / 'current-source-hashes-after.json'), 'source inventory differs')
    need(deps.plan(plan['targets'], extra_roots=[GENERATED]) == plan, 'independent full source closure differs')

    # Reconstruct from the original583 independent record, not from the new
    # derivation's assertions, and retain the independently reviewed old import bridge.
    original = read(CLOUD / 'evidence/partial583-independent-v1/actual-review-v1.json')
    rows = original['all_source_object_copy_compilation_chains']
    need(original['source_modules'] == len(rows) == 583 and original['certificate_sha256'] == prior['partial_certificate_sha256'], 'wrong original metadata')
    old_import_review = read(CLOUD / 'name-physical-reflag-launch-independent-review-v1.json')
    old_anchor = read(CLOUD / 'name-physical-reflag-launch-v2-original-anchor-addendum-v1.json')
    need(old_anchor['old_independent_review_sha256'] == sha(CLOUD / 'name-physical-reflag-launch-independent-review-v1.json'), 'old independent import/reuse review anchor')
    for p, h in old_anchor['inputs_sha256'].items():
        need(sha(p) == h, 'old anchor input differs')
    inventory = read(CLOUD / 'evidence/name-physical-reflag-launch-source-v2/verified-origin-source-object-hashes.json')
    need(inventory == read(CLOUD / 'evidence/name-physical-reflag-launch-source-v1/verified-origin-source-object-hashes.json') and len(inventory) == 1154, 'original metadata byte inventory differs')
    candidates, inventory_expected, excluded = {}, {}, {}
    for n, row in rows.items():
        if n not in plan['modules']:
            excluded[n] = 'absent_from694_source_closure'
            continue
        need(n in prior['source_topology_reuse_candidates'] and n in prior_plan['modules'], 'original import bridge absent')
        need(row['source_sha256'] == plan['modules'][n]['sha256'] == prior_plan['modules'][n]['sha256'], 'original matching source identity changed')
        candidates[n] = {'source_sha256': row['source_sha256'], 'object_sha256': row['object_sha256'],
                         'imports': prior_plan['modules'][n]['imports']}
        for suffix, key in (('.v', 'source_sha256'), ('.vo', 'object_sha256')):
            inventory_expected[str(ORIGIN / (n + suffix))] = row[key]
    need(inventory_expected == inventory, 'original583 row hashes disagree with old577 inventory')
    reused = set()
    for name in plan['order']:
        old = candidates.get(name)
        row = plan['modules'][name]
        if old and old['source_sha256'] == row['sha256'] and set(old['imports']) == set(row['imports']) and set(row['imports']) <= reused:
            reused.add(name)
    need(reused == full.select_reuse(candidates, plan) == set(prior['source_topology_reuse_candidates']), 'original reuse fixed point differs')
    fresh = [n for n in plan['order'] if n not in reused]
    need((len(reused), len(fresh), len(excluded)) == (577, 117, 6), 'wrong metadata-derived partition')
    reuse_record = read(FROZEN / 'original583-reuse-derivation.json')
    need(reuse_record['origin_candidate_metadata'] == candidates and reuse_record['excluded_original_modules'] == excluded
         and reuse_record['reuse_in_new_topological_order'] == [n for n in plan['order'] if n in reused]
         and reuse_record['fresh_compile_in_order'] == candidate['fresh_compile_in_order'] == fresh
         and reuse_record['source_topology_reuse_candidates'] == candidate['source_topology_reuse_candidates'] == sorted(reused), 'new reuse derivation mismatch')
    need(fresh[:51] == prior['fresh_compile_in_order'], 'old51 fresh compile prefix changed')

    argv = copy.deepcopy(prior['command_argv'])
    replacements = {'--plan': str(CLOUD / 'persistent-string-promotion-linux-dependencies-v1.json'),
                    '--source-pins': str(CLOUD / 'persistent-string-promotion-linux-source-pins-v1.json'),
                    '--build': '/workspace/.proof-native/linux-persistent-string-promotion-v1'}
    for flag, value in replacements.items():
        argv[argv.index(flag) + 1] = value
    need(candidate['command_argv'] == argv, 'literal argv has an unreviewed delta')
    parsed = reviewed.parse_launch_argv(argv, True)
    producer_path = CLOUD / 'rocq_extend_partial_v3.py'
    tree = ast.parse(producer_path.read_text())
    body = next(n.body for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == 'main')
    parser_nodes = []
    for node in body:
        if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'args' for t in node.targets):
            break
        parser_nodes.append(node)
    namespace = {'argparse': argparse, 'Path': Path, '__doc__': driver.__doc__}
    exec(compile(ast.Module(body=parser_nodes, type_ignores=[]), '<independent-producer-argparse-only>', 'exec'), namespace)
    args = namespace['parser'].parse_args(argv[2:])
    # Execute only the producer's actual fixed-profile for-loop, never main,
    # path resolution, code_guard, a verifier, a build operation or a tool.
    policy_loop = next(n for n in body if isinstance(n, ast.For) and isinstance(n.iter, ast.Call)
                       and isinstance(n.iter.func, ast.Attribute) and isinstance(n.iter.func.value, ast.Name)
                       and n.iter.func.value.id == 'PROFILE')
    exec(compile(ast.Module(body=[policy_loop], type_ignores=[]), '<independent-fixed-policy-only>', 'exec'),
         {'args': args, 'PROFILE': driver.PROFILE})
    request = {k: str(v) if isinstance(v, Path) else [str(p) for p in v] if isinstance(v, list) else v for k, v in vars(args).items()}
    request['resource_contract'] = driver.resource_contract()
    need(request == parsed == candidate['outer_request_expected'] == read(FROZEN / 'expected-request.json'), 'actual parsers/request differ')
    need(all(type(request[k]) is float for k in reviewed.NUMERIC), 'producer numeric types differ')
    need(encoded(request) == (FROZEN / 'expected-request.json').read_bytes(), 'producer request serialization differs')
    need(request['resource_contract'] == prior['resource_contract'] == candidate['resource_contract'], 'old resource contract changed')
    need(driver.PROFILE == {'compile_seconds': 300, 'compile_rss_gib': 4, 'audit_seconds': 3600, 'audit_rss_gib': 4, 'reserve_gib': 7}, 'fixed profile changed')
    policies = {n: {'source_sha256': pins[n], 'policy': driver.compile_policy(n, pins[n])} for n in fresh}
    baseline = driver.runner_policy(300, 4 * linux_job.GIB)
    exceptional = {n: row for n, row in policies.items() if row['policy'] != baseline}
    need(set(exceptional) == {'AguaLTypedNameStringInternPush', 'AguaLTypedNameStringInternSlices', 'AguaLTypedNameStringInternModel'}, 'exception set differs')
    need(all(row['policy'] == driver.runner_policy(45, linux_job.GIB) and driver.LINUX_PENDING_SOURCE_PINS[n] == row['source_sha256'] for n, row in exceptional.items()), 'exception is not exact existing source/policy')
    need(len(policies) - len(exceptional) == 114 and policies == read(FROZEN / 'fresh-source-compile-policies.json'), 'per-source schedule differs')
    need(candidate['fresh_compile_policy']['exceptions'] == exceptional and candidate['fresh_compile_policy']['baseline'] == baseline
         and candidate['fresh_compile_policy']['baseline_modules'] == 114 and candidate['fresh_compile_policy']['exact_source_exception_modules'] == 3, 'candidate resource split differs')
    need(candidate['kernel_policy'] == driver.runner_policy(3600, 4 * linux_job.GIB), 'kernel policy differs')
    need(candidate['python'] == prior['python'], 'historical Python metadata identity changed')
    for key in ('ready', 'execution_authorization', 'actual_job_started', 'proof_tools_executed', 'proof_lock_acquired', 'proof_acceptance', 'full_port_complete'):
        need(candidate[key] is False, 'candidate overclaim:' + key)
    need(candidate['queue_proposal']['only_after'] == 'native conagua default actual job'
         and candidate['queue_proposal']['supersedes_unexecuted628v2_if_root_approves'] is True
         and sha(candidate['queue_proposal']['preserved628v2_root_launch_path']) == candidate['queue_proposal']['preserved628v2_root_launch_sha256'], 'queue proposal or old launch differs')
    for p, h in {**controls, **sources}.items():
        need(sha(p) == h, 'source/control changed during review')
    DEST.mkdir(exist_ok=False)
    write(DEST / 'verified-input-hashes.json', {**controls, **sources})
    write(DEST / 'recomputed-original583-reuse.json', {'origin_candidate_metadata': candidates,
          'excluded_original_modules': excluded, 'reused_in_topological_order': [n for n in plan['order'] if n in reused],
          'fresh_in_topological_order': fresh, 'historical1154_inventory_equals_original583_rows': True,
          'current_origin_bytes_or_receipt_chain_rechecked': False, 'proof_acceptance': False, 'full_port_complete': False})
    record = {'schema': 'persistent_string_promotion_independent_launch_source_review_v1',
        'status': 'source_only_launch_candidate_review_passed_pending_root_serial_decision',
        'recorded_utc': datetime.now(timezone.utc).isoformat(), 'source_review_pass': True, 'blocking_findings': [],
        'review_script_sha256': sha(__file__), 'candidate_sha256': sha(CANDIDATE), 'manifest_sha256': sha(FROZEN / 'manifest.json'),
        'plan_sha256': candidate['plan_sha256'], 'source_pins_sha256': candidate['source_pins_sha256'],
        'root_source_review_sha256': PINS[CLOUD / 'persistent-string-promotion-root-source-review-v1.json'],
        'reuse_derivation_sha256': sha(FROZEN / 'original583-reuse-derivation.json'),
        'expected_request_sha256': sha(FROZEN / 'expected-request.json'), 'module_count': 694, 'import_edges': 6675,
        'targets': plan['targets'], 'expected_reuse': 577, 'expected_fresh_compiles': 117, 'expected_whole_recursive_kernel': 694,
        'baseline_fresh_modules': 114, 'existing_exact_source_exceptions': exceptional,
        'kernel_policy': candidate['kernel_policy'], 'complete_resource_contract_unchanged': True,
        'pure_frozen_reviewer_parser_and_actual_producer_argparse_and_profile_loop_agree': True,
        'exact_request_bytes_and_numeric_float_types_checked': True,
        'all694_current_source_hashes_imports_and_reachable_topology_checked': True,
        'old628_rows_order_target_prefix_and_pool_nat_repairs_retained': True,
        'original583_metadata_only_derivation_and_old577_import_bridge_checked': True,
        'original1154_metadata_inventory_equals_original_reviewed583_source_object_hashes': True,
        'source_and_controls_rehashed_before_after': len({**controls, **sources}),
        'input_hashes': {'path': str((DEST / 'verified-input-hashes.json').relative_to(ROOT)), 'sha256': sha(DEST / 'verified-input-hashes.json')},
        'queue_proposal_only': candidate['queue_proposal'], 'old628v2_retained_unmodified': True,
        'python_identity_from_frozen_metadata_only': True, 'current_python_resolution_or_binary_read': False,
        'limits': ['Pure source/metadata review only; current original583 receipt chain, sources/objects, toolchain and fresh destination absence remain mandatory live root/producer preflight checks.',
                   'Source-reviewed single successful persistent string promotion only. No new compilation/kernel/correspondence result; recursive promoteN, physical scratch reset, failure restoration and native/full-port work remain open.',
                   'Root alone may supersede the unrun628v2 queue entry after native conagua default, perform admission and authorize the real serial job.'],
        'live_origin_build_prefix_proof_artifact_or_native_output_read': False,
        'failed_generation_or_archive_blob_read': False, 'future_build_path_inspected': False,
        'proof_tools_compiler_kernel_coqdep_or_native_executed': False, 'proof_lock_acquired': False,
        'current_origin_receipt_chain_or_object_bytes_reaudited': False,
        'source_edits': False, 'prior_record_mutations': False, 'actual_job_started': False,
        'ready': False, 'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False}
    write(OUT, record)
    files = [Path(__file__), OUT, DEST / 'verified-input-hashes.json', DEST / 'recomputed-original583-reuse.json']
    write(DEST / 'manifest.json', {'schema': 'persistent_string_promotion_independent_launch_review_freeze_v1',
        'files': {str(p.relative_to(ROOT)): sha(p) for p in files}, 'execution_authorization': False,
        'proof_acceptance': False, 'full_port_complete': False})
    for p in [OUT, *[p for p in DEST.iterdir() if p.is_file()]]:
        p.chmod(0o444)
    print(json.dumps({'review': str(OUT.relative_to(ROOT)), 'review_sha256': sha(OUT),
        'manifest_sha256': sha(DEST / 'manifest.json'), 'verified_source_and_control_files': record['source_and_controls_rehashed_before_after'],
        'modules': 694, 'reuse': 577, 'fresh': 117, 'baseline_compiles': 114, 'existing_exception_compiles': 3}, indent=2))


if __name__ == '__main__':
    main()
