#!/usr/bin/env python3
"""Freeze the authorized seven nat qualifications and a source-only retry.

This does not read the failed build, reopen its archive, run coqdep, acquire a
proof lock, compile, check a kernel, or change the root's serial queue.
"""
import argparse
import ast
import copy
from datetime import datetime, timezone
import difflib
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[3]
CLOUD = ROOT / 'verification/cloud'
DEST = CLOUD / 'evidence/name-physical-reflag-launch-source-v2'
DIAG = CLOUD / 'evidence/pool-copy0-literal-scope-diagnosis-v1'
FAILURE = CLOUD / 'evidence/name-physical-reflag-failure-v1'
BUILD = Path('/workspace/.proof-native/linux-name-promotion-reflag-v2')
PREFIX = Path('/workspace/.proof-native/opam/conleche-linux')
ORIGIN = Path('/workspace/.proof-native/linux-push-writer-partial583-v1')
PLAN = CLOUD / 'name-physical-reflag-linux-dependencies-v2.json'
PINS = CLOUD / 'name-physical-reflag-linux-source-pins-v2.json'
CANDIDATE = CLOUD / 'name-physical-reflag-launch-candidate-v2.json'
DRIVER = CLOUD / 'rocq_extend_partial_v3.py'
OLD_PLAN = CLOUD / 'name-physical-reflag-linux-dependencies-v1.json'
OLD_PINS = CLOUD / 'name-physical-reflag-linux-source-pins-v1.json'
OLD_CANDIDATE = CLOUD / 'name-physical-reflag-launch-candidate-v1.json'
CHANGED = ['AguaLArenaPoolCopy0Loop', 'AguaLArenaPoolCopy0Memory', 'AguaLArenaPoolCopy0']
ANCHORS = {
    OLD_PLAN: '5478c9e4ee053625b71e2ca53aaf8c35e3abe597cc05b07625f671c9a485ce78',
    OLD_PINS: '33f4cd56ae3b5cccc179ef02eb81475cff35b022c729ec593716c8e669d35668',
    OLD_CANDIDATE: '2ccdfedfae21803113e5e1efe9abfd60a8a85709d815b3f3d84ef3f5c5188b96',
    CLOUD / 'name-physical-reflag-root-launch-plan-v1.json': '1314f1a66f7ffcd08723f43ced4f7f617572b60899ffd43b448157a67f638f93',
    CLOUD / 'name-physical-reflag-root-source-review-v1.json': '852aba1434e42d131edc3377758670fc85d01e28f30a43d6ac90936ea6e18c4f',
    CLOUD / 'name-physical-reflag-launch-independent-review-v1.json': 'e5badd56ffe999dda8eb9c44606bf2cd1cdd677fbf1c3ec30e8f2e4ab5f3523c',
    CLOUD / 'evidence/name-physical-reflag-launch-source-v1/manifest.json': '51a8cc849234e1b8e6a6528d855089d36a078c3c3c358d780a80eeeccc03c85f',
    DIAG / 'diagnosis.json': 'ee9c2657f73506c8403b8bad6b343c535bb179ef77a75c4535a234a181014c0e',
    DIAG / 'proposed-nat-qualifications.patch': '01f08739fa710ac7f5493fcfe1678f507c971e16f46e4f590ab096db82165d92',
    FAILURE / 'archive-manifest.json': 'cf4d8ea59e66cb615170d46087a1d3680000ea199faf3ec5f789c81243283534',
    FAILURE / 'failure-scope.json': '0ba6648f90d3e23a2999654f929d7944012d1df699b6804498678fe2b713da87',
    CLOUD / 'evidence/name-physical-reflag-actual-launch-v1/outer-outcome.json': '3db60112402b37dfb54894debe953eb437b5cd1645e13d11d78da30912731552',
    CLOUD / 'evidence/name-physical-reflag-actual-launch-v1/outer-session-collection.json': '76eeada9f8d8f5818539381620e903900d40c0cef6a626f660dd5bc0cb8e0134',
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


def write_bytes(path, data):
    with Path(path).open('xb') as f:
        f.write(data)
        f.flush()
        os.fsync(f.fileno())


def write(path, obj):
    write_bytes(path, encoded(obj))


def blocked(*args, **kwargs):
    raise RuntimeError('process execution or proof-lock operation forbidden in source-only preparation')


def declaration(text, kind, name):
    start = re.search(r'^' + kind + r' ' + name + r'\b', text, re.M)
    need(start is not None, 'missing declaration ' + name)
    tail = text[start.start():]
    if kind in ('Definition', 'Fixpoint'):
        end = re.search(r'\.(?=\n|$)', tail)
        need(end is not None, 'missing definition terminator')
        return {'declaration': tail[:end.end()], 'proof': None}
    proof = tail.index('Proof.')
    end = tail.index('Qed.', proof) + len('Qed.')
    return {'declaration': tail[:proof].rstrip(), 'proof': tail[proof:end]}


def main():
    subprocess.Popen = blocked
    fcntl.flock = blocked
    for p in (DEST, PLAN, PINS, CANDIDATE, BUILD):
        need(not p.exists() and not p.is_symlink(), 'fresh destination already exists: ' + str(p))
    need(PREFIX.is_dir(), 'selected prefix absent')
    for path, digest in ANCHORS.items():
        need(sha(path) == digest, 'pinned input changed: ' + str(path))
    old_candidate = read(OLD_CANDIDATE)
    controls = {**{str(p): h for p, h in ANCHORS.items()}, **old_candidate['reviewed_controls_sha256']}
    old_freeze = read(CLOUD / 'evidence/name-physical-reflag-launch-source-v1/manifest.json')
    controls.update({str(ROOT / p): h for p, h in old_freeze['files'].items()})
    for path, digest in controls.items():
        need(sha(path) == digest, 'frozen control changed: ' + path)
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
    need(sha(DRIVER) == '0e7ad07f9dd7793d0dafed45026bcf71df2aff287386f9954a8e5a60d3590417', 'wrong producer')

    # The failed build and archive blob are deliberately never accessed here.
    archive, failure = read(FAILURE / 'archive-manifest.json'), read(FAILURE / 'failure-scope.json')
    need(archive['status'] == 'complete_archive_stream_readback_and_unchanged_original_inventory_verified'
         and archive['whole_generation_included'] and archive['archive_complete_member_set_equal']
         and archive['archive_all_regular_file_bytes_rehashed']
         and archive['before_after_byte_and_identity_inventory_equal'], 'whole-generation preservation is not certified')
    need(archive['archive']['sha256'] == '87beb5ab44282f24ab2a8bab0a95bf3de62bbd52752cf5340680198ad0c07a2c', 'wrong failed archive')
    need(failure['failed_module'] == 'AguaLArenaPoolCopy0Loop' and failure['failed_actual_dependency_position_one_based'] == 619
         and failure['successful_prefix_modules'] == 618 and failure['successful_new_compiles'] == 41
         and failure['reused_partial_certificate_objects'] == 577 and failure['new_recursive_kernel_executed'] is False
         and failure['certificate_issued'] is False and failure['reusable_origin_created'] is False, 'wrong failure scope')

    diagnosis = read(DIAG / 'diagnosis.json')
    need(len(diagnosis['scanned_sources']) == 14 and len(diagnosis['proposed_edits']) == 7, 'wrong authorized diagnosis')
    before, after, diagnostic_inputs = {}, {}, {}
    for relative, row in diagnosis['scanned_sources'].items():
        path = ROOT / relative
        current = path.read_bytes()
        if path.stem in CHANGED:
            original = (DIAG / 'originals' / path.name).read_bytes()
            need(hashlib.sha256(original).hexdigest() == row['sha256'], 'original snapshot changed')
            expected = original.decode()
            for edit in diagnosis['proposed_edits']:
                if edit['module'] == path.stem:
                    need(expected.count(edit['before']) == 1, 'ambiguous authorized edit')
                    expected = expected.replace(edit['before'], edit['after'], 1)
            need(current == expected.encode(), 'current source differs from exact authorized edits: ' + relative)
        else:
            original = current
            need(sha(path) == row['sha256'], 'unrelated diagnostic source changed: ' + relative)
        before[path.name], after[path.name] = original, current
        diagnostic_inputs[relative] = {'before_sha256': row['sha256'], 'after_sha256': sha(path),
                                       'changed': original != current}
    actual_patch = ''.join(''.join(difflib.unified_diff(before[n + '.v'].decode().splitlines(True),
        after[n + '.v'].decode().splitlines(True), fromfile='a/rocq/' + n + '.v', tofile='b/rocq/' + n + '.v')) for n in CHANGED)
    need(actual_patch.encode() == (DIAG / 'proposed-nat-qualifications.patch').read_bytes(), 'actual diff is not authorized patch')

    classified = []
    for module, kind, name, expected_part, count in [
        (CHANGED[0], 'Definition', 'poolCopy0Body', 'declaration', 1),
        (CHANGED[0], 'Fixpoint', 'copy0Words', 'declaration', 1),
        (CHANGED[0], 'Lemma', 'cp0W_step', 'proof', 1),
        (CHANGED[1], 'Lemma', 'copy0_step_room', 'declaration', 1),
        (CHANGED[2], 'Theorem', 'pool_copy0_body_success', 'proof', 2),
        (CHANGED[2], 'Theorem', 'pool_copy0_literal_success', 'proof', 1),
    ]:
        prior = declaration(before[module + '.v'].decode(), kind, name)
        current = declaration(after[module + '.v'].decode(), kind, name)
        changed_parts = [k for k in prior if prior[k] != current[k]]
        need(changed_parts == [expected_part], 'declaration/proof classification mismatch: ' + name)
        classified.append({'module': module, 'kind': kind, 'name': name, 'changed_part': expected_part,
                           'edit_count': count, 'before': prior, 'after': current})
    inventories = {}
    for module in CHANGED:
        old, new = before[module + '.v'].decode(), after[module + '.v'].decode()
        pattern = r'^(Definition|Fixpoint|Lemma|Theorem)\s+(\w+)'
        need(re.findall(pattern, old, re.M) == re.findall(pattern, new, re.M), 'declaration inventory changed')
        assumptions = r'^Print Assumptions .*\.$'
        need(re.findall(assumptions, old, re.M) == re.findall(assumptions, new, re.M), 'assumptions audit target changed')
        inventories[module] = {'declarations': re.findall(pattern, new, re.M),
                               'print_assumptions': re.findall(assumptions, new, re.M)}

    old_plan, old_pins = read(OLD_PLAN), read(OLD_PINS)
    plan = copy.deepcopy(old_plan)
    for name in CHANGED:
        need(old_plan['modules'][name]['sha256'] == diagnostic_inputs['rocq/' + name + '.v']['before_sha256'], 'old plan source mismatch')
        plan['modules'][name]['sha256'] = diagnostic_inputs['rocq/' + name + '.v']['after_sha256']
    restored = copy.deepcopy(plan)
    for name in CHANGED:
        restored['modules'][name]['sha256'] = old_plan['modules'][name]['sha256']
    need(restored == old_plan and plan != old_plan, 'plan mutation exceeds three source hashes')
    need(deps.plan(plan['targets'], extra_roots=[Path('/workspace/.proof-native/linux-generated')]) == plan, 'current complete source topology differs')
    extension.validate_plan(plan)
    pins = {name: row['sha256'] for name, row in plan['modules'].items()}
    need(old_pins == {name: row['sha256'] for name, row in old_plan['modules'].items()}, 'old pins incomplete')
    need(set(name for name in pins if pins[name] != old_pins[name]) == set(CHANGED), 'pins delta differs')
    need(len(plan['modules']) == len(plan['order']) == len(pins) == 628, 'wrong closure size')
    edges = sum(len(row['imports']) for row in plan['modules'].values())
    need(edges == 5776, 'wrong import-edge count')
    source_paths = {}
    for name, row in plan['modules'].items():
        path = (ROOT / row['path']).resolve(strict=True)
        need(path.is_relative_to(ROOT / 'rocq') or path.is_relative_to('/workspace/.proof-native/linux-generated'), 'unexpected source root')
        need(sha(path) == row['sha256'] and deps.imports(path) == row['imports'], 'current source/import changed')
        source_paths[str(path)] = row['sha256']

    certificate, info = read(ORIGIN / 'partial-result.json'), read(ORIGIN / 'origin-info.json')
    need(certificate['status'] == 'partial_recursive_kernel_certification_passed' and certificate['source_modules'] == 583
         and certificate['proof_acceptance'] is False and certificate['full_port_complete'] is False, 'wrong original certificate')
    reused = extension.select_reuse(info['modules'], plan)
    fresh = [name for name in plan['order'] if name not in reused]
    need(len(reused) == 577 and len(fresh) == 51, 'wrong original reuse/fresh split')
    need(sorted(reused) == old_candidate['source_topology_reuse_candidates']
         and fresh == old_candidate['fresh_compile_in_order'], 'reuse/fresh identity or order changed')
    need(not set(CHANGED) & set(reused), 'changed source selected for reuse')
    origin_bytes = {}
    for name in sorted(reused):
        for suffix, key in [('.v', 'source_sha256'), ('.vo', 'object_sha256')]:
            path = ORIGIN / (name + suffix)
            need(sha(path) == info['modules'][name][key], 'original certified source/object changed')
            origin_bytes[str(path)] = info['modules'][name][key]

    argv = copy.deepcopy(old_candidate['command_argv'])
    for flag, value in [('--plan', PLAN), ('--source-pins', PINS), ('--build', BUILD)]:
        argv[argv.index(flag) + 1] = str(value)
    parsed = reviewer.parse_launch_argv(argv, True)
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
    need(driver.PROFILE == {'compile_seconds': 300, 'compile_rss_gib': 4, 'audit_seconds': 3600, 'audit_rss_gib': 4, 'reserve_gib': 7}, 'fixed profile changed')
    need(request['resource_contract'] == old_candidate['resource_contract'], 'resource contract/exception changed')
    normalized = copy.deepcopy(request)
    for key in ('plan', 'source_pins', 'build'):
        normalized[key] = old_candidate['outer_request_expected'][key]
    need(normalized == old_candidate['outer_request_expected'], 'unexpected request delta')
    need(all(driver.compile_policy(name, pins[name]) == driver.runner_policy(300, 4 * linux_job.GIB) for name in fresh), 'fresh source policy changed')
    python_which = shutil.which('python3')
    need(python_which is not None, 'python3 unavailable')
    python_path = Path(python_which).resolve(strict=True)
    python = {'command_token': 'python3', 'which_path': python_which, 'resolved_path': str(python_path), 'sha256': sha(python_path)}
    need(python == old_candidate['python'], 'literal interpreter identity changed')

    preserved = {}
    for pattern in ['pool-copy0-facts-*.json', 'pool-copy0-string-query-*.json',
                    'name-string-promotion-bracket-*.json', 'name-physical-reflag-*.json']:
        for path in CLOUD.glob(pattern):
            preserved[str(path)] = sha(path)
    DEST.mkdir(exist_ok=False)
    for subdir in ('before', 'after', 'prior-controls'):
        (DEST / subdir).mkdir()
    for name in before:
        write_bytes(DEST / 'before' / name, before[name])
        write_bytes(DEST / 'after' / name, after[name])
    snapshot_inputs = [OLD_PLAN, OLD_PINS, OLD_CANDIDATE,
        CLOUD / 'name-physical-reflag-root-launch-plan-v1.json', DIAG / 'diagnosis.json',
        FAILURE / 'archive-manifest.json', FAILURE / 'failure-scope.json',
        CLOUD / 'evidence/name-physical-reflag-actual-launch-v1/outer-outcome.json',
        CLOUD / 'evidence/name-physical-reflag-actual-launch-v1/outer-session-collection.json']
    for path in snapshot_inputs:
        write_bytes(DEST / 'prior-controls' / path.name, path.read_bytes())
    write_bytes(DEST / 'authorized-and-actual.patch', actual_patch.encode())
    write(PLAN, plan)
    write(PINS, pins)
    write(DEST / 'expected-request.json', request)
    write(DEST / 'verified-current-source-hashes.json', source_paths)
    write(DEST / 'verified-origin-source-object-hashes.json', origin_bytes)
    write(DEST / 'preserved-prior-plans-and-launches.json', preserved)
    source_review = {
        'schema': 'pool_copy0_explicit_nat_source_classification_v2', 'status': 'source_only_preparation_for_independent_review',
        'preparation_script_sha256': sha(__file__), 'authorized_patch_sha256': sha(DIAG / 'proposed-nat-qualifications.patch'),
        'diagnostic_inputs': diagnostic_inputs, 'changed_modules': CHANGED,
        'edit_count': 7, 'definition_edits': 2, 'theorem_statement_edits': 1, 'proof_local_edits': 4,
        'declaration_classification': classified, 'unchanged_declaration_and_assumptions_inventories': inventories,
        'nonproof_text_changed': True, 'textual_identity_claimed': False,
        'kernel_established_definitional_equality_to_failed_old_source_claimed': False,
        'interpretation': 'Explicit nat register destination 2 and Datatypes.S successor constructor. Two definition texts and one theorem premise text change; four edits are within proofs. Exact authorized diff adds no premise or conclusion and weakens no endpoint condition. The original failed declaration has no accepted elaboration here; intended meaning is a source-level assessment, not a kernel result.',
        'observed_prior_error': 'Only the list Z versus list nat error at Loop line23 was observed. The other six qualifications address source-diagnosed S name resolution hazards, not six observed compiler errors.',
        'plan_delta': {'old_sha256': sha(OLD_PLAN), 'new_sha256': sha(PLAN), 'module_count': 628,
                       'import_edges': edges, 'same_order_paths_imports_targets_and_all_other_fields': True,
                       'exactly_three_source_hash_changes': {n: {'before': old_pins[n], 'after': pins[n]} for n in CHANGED}},
        'source_edits_performed_by_preparer': False, 'proof_tools_executed': False, 'proof_lock_acquired': False,
        'proof_acceptance': False, 'full_port_complete': False,
    }
    write(DEST / 'source-classification.json', source_review)
    candidate = copy.deepcopy(old_candidate)
    candidate.update({
        'schema': 'name_physical_reflag_partial583_launch_candidate_v2',
        'status': 'source_only_nat_qualification_retry_candidate_pending_root_and_independent_review',
        'recorded_utc': datetime.now(timezone.utc).isoformat(), 'command_argv': argv,
        'plan_sha256': sha(PLAN), 'source_pins_sha256': sha(PINS), 'python': python,
        'outer_request_expected': request, 'outer_request_expected_sha256': sha(DEST / 'expected-request.json'),
        'outer_request_expected_file': str((DEST / 'expected-request.json').relative_to(ROOT)),
        'reviewed_controls_sha256': controls, 'preparation_script_sha256': sha(__file__),
        'source_classification': {'path': str((DEST / 'source-classification.json').relative_to(ROOT)),
                                  'sha256': sha(DEST / 'source-classification.json')},
        'source_delta_from_v1': source_review['plan_delta'],
        'queue_constraint': {'unchanged_parent_priority': True,
                             'only_after': ['HOL static32 actual job', 'native conagua default actual job'],
                             'candidate_does_not_assign_or_acquire_serial_slot': True},
        'prior_failure': {'metadata_only_read': True, 'failed_build_read': False, 'archive_blob_read': False,
                          'archive_manifest_sha256': sha(FAILURE / 'archive-manifest.json'),
                          'archive': archive['archive'], 'failure_scope_sha256': sha(FAILURE / 'failure-scope.json'),
                          'old_generation_anchors': failure['anchors'], 'failed_receipt': failure['failed_receipt'],
                          'outer_outcome_sha256': sha(CLOUD / 'evidence/name-physical-reflag-actual-launch-v1/outer-outcome.json'),
                          'outer_collection': failure['outer_collection'], 'outer_exit_code': 1,
                          'successful_prefix': 618, 'reused_original': 577, 'new_successful_compiles': 41,
                          'failed_module': 'AguaLArenaPoolCopy0Loop', 'failed_actual_dependency_position_one_based': 619,
                          'new_recursive_kernel_executed': False, 'certificate_issued': False,
                          'failed_extension_reuse_authorized': False},
        'preparation_checks': {'frozen35c_parse_launch_argv_passed': True,
            'independent_frozen_producer_argparse_matches': True,
            'all628_current_sources_and_complete_import_graph_checked': True,
            'exact_seven_edits_and_three_hash_deltas_checked': True,
            'all14_diagnostic_inputs_checked_and_before_after_frozen': True,
            'reused577_original_source_and_object_bytes_checked': True,
            'previous_plan_and_launch_bytes_unchanged': True, 'fresh_destination_absent': True,
            'unchanged_complete_resource_contract_including_exceptions': True,
            'full_origin_receipt_chain_replayed_by_preparer': False,
            'actual_request_or_completed_result_or_active_Main_read': False,
            'failed_build_or_archive_blob_read': False},
        'prelaunch_requirements': [
            'Independent source/map review and root review of this version are still required.',
            'Retain root queue: only after HOL static32 and native conagua default. Root assigns the sole serial proof slot and performs live admission.',
            *old_candidate['prelaunch_requirements'][1:],
            'Never import the 41 successful compiler objects or any other result from the failed v1 extension. Reuse exactly577 from the original certified partial583; compile all51 fresh and independently audit the whole628.',
        ],
        'proof_tools_executed': False, 'proof_lock_acquired': False, 'actual_job_started': False,
        'execution_authorization': False, 'ready': False, 'proof_acceptance': False, 'full_port_complete': False,
    })
    write(CANDIDATE, candidate)
    for path, digest in {**controls, **preserved, **source_paths, **origin_bytes}.items():
        need(sha(path) == digest, 'bound bytes changed during source-only preparation: ' + path)
    need(not BUILD.exists() and not BUILD.is_symlink(), 'destination appeared during source-only preparation')
    need(shutil.which('python3') == python_which and Path(python_which).resolve(strict=True) == python_path
         and sha(python_path) == python['sha256'], 'interpreter changed')
    files = [Path(__file__), PLAN, PINS, CANDIDATE, *sorted(p for p in DEST.rglob('*') if p.is_file())]
    manifest = {'schema': 'name_physical_reflag_nat_retry_source_freeze_v2',
        'files': {str(p.relative_to(ROOT)): sha(p) for p in files}, 'proof_tools_executed': False,
        'proof_lock_acquired': False, 'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False}
    write(DEST / 'manifest.json', manifest)
    for p in [PLAN, PINS, CANDIDATE, *[p for p in DEST.rglob('*') if p.is_file()]]:
        p.chmod(0o444)
    for directory in [DEST / 'before', DEST / 'after', DEST / 'prior-controls', DEST, CLOUD]:
        fd = os.open(directory, os.O_RDONLY | os.O_DIRECTORY)
        try:
            os.fsync(fd)
        finally:
            os.close(fd)
    print(json.dumps({'plan_sha256': sha(PLAN), 'pins_sha256': sha(PINS), 'candidate_sha256': sha(CANDIDATE),
        'source_classification_sha256': sha(DEST / 'source-classification.json'),
        'expected_request_sha256': sha(DEST / 'expected-request.json'), 'manifest_sha256': sha(DEST / 'manifest.json'),
        'source_modules': 628, 'import_edges': edges, 'expected_reuse': len(reused), 'expected_compile': len(fresh),
        'expected_recursive_kernel_modules': 628, 'changed_sources': CHANGED, 'build': str(BUILD)}, indent=2))


if __name__ == '__main__':
    main()
