"""Root-owned finite preparation; never launches the runner or auditor."""
import argparse
import ast
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import shutil

ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = ROOT / 'verification/cloud'
OUT = CLOUD / 'evidence/hol-remaining100-completed-audit-activation-v2'
GUARD = CLOUD / 'evidence/guard-hol-remaining100-completed-audit-v2.py'
GUARD_SHA = 'd7bbef9e4bb2f28865fe20d1081187117dbe7e9d94c8620050d759af1115a3b1'
RECIPE = CLOUD / 'hol-remaining100-completed-audit-launch-recipe-v2.json'
RECIPE_SHA = '44cbe0a3ea1437532fb717b9ca4009dedb4fd7060fd21fefbf5e805d149cbd72'
SOURCE_REVIEW = CLOUD / 'hol-remaining100-completed-audit-root-source-review-v2.json'
SOURCE_REVIEW_SHA = 'a01c6923f40e9fb6950fa31d88f75ff07cba7ff94a9f0627791fc7cd40d2e041'
CERT = CLOUD / 'evidence/hol-remaining100-reconnect-v1/root-recovered-session.json'
CERT_SHA = 'd35e0aa7f00d6bd836e198d690e8d5e52d6a7ae5a7e1ff8493473bcac0576dea'
OUTER_LOADER = CLOUD / 'evidence/hol-remaining100-completed-audit-outer-source-v1/outer-exact-buffer-loader.py'
OUTER_LOADER_SHA = 'dc92568ec745400e5a6af58d894bf19b78d524fd531cc802360b41f4f4d85479'


def require(value, message):
    if not value:
        raise ValueError(message)


def stamp():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def descriptor(path):
    return {'path': str(path), 'sha256': digest(path)}


def write(path, value):
    data = (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + '\n').encode()
    with Path(path).open('xb') as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())
    return {'path': str(path), 'sha256': hashlib.sha256(data).hexdigest()}


def load_functions():
    source = GUARD.read_bytes()
    require(hashlib.sha256(source).hexdigest() == GUARD_SHA, 'guard source hash')
    tree = ast.parse(source)
    names = {'require', 'integer', 'regular_bytes', 'utc', 'GroupScanRefusal',
             'parse_fresh_proc_stat', 'scan_groups'}
    nodes = [n for n in tree.body if isinstance(n, (ast.FunctionDef, ast.ClassDef)) and n.name in names]
    require({n.name for n in nodes} == names, 'complete selected source functions')
    import stat
    scope = {'__name__': '_root_selected_guard_functions', 'Path': Path,
             'datetime': datetime, 'hashlib': hashlib, 'os': os, 're': re, 'stat': stat}
    exec(compile(ast.Module(body=nodes, type_ignores=[]), str(GUARD), 'exec'), scope)
    return scope


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('phase', choices=('verify', 'activate'))
    parser.add_argument('--outer-review', required=True)
    parser.add_argument('--outer-review-sha256', required=True)
    parser.add_argument('--preflight-sha256')
    args = parser.parse_args()
    functions = load_functions()
    read = functions['regular_bytes']
    def document(path, sha):
        return json.loads(read(Path(path), sha))
    recipe = document(RECIPE, RECIPE_SHA)
    source_review = document(SOURCE_REVIEW, SOURCE_REVIEW_SHA)
    certificate = document(CERT, CERT_SHA)
    outer_ref = {'path': args.outer_review, 'sha256': args.outer_review_sha256}
    outer_review = document(**dict(path=outer_ref['path'], sha=outer_ref['sha256']))
    require(outer_review['schema'] == 'hol_remaining100_completed_audit_outer_root_source_review_v1'
            and outer_review['source_review_passed'] is True
            and outer_review['blocking_findings'] == []
            and outer_review['execution_authorization'] is False, 'outer source review')
    require(certificate['later_jobs'] == [] and certificate['all_later_jobs_listed'] is True,
            'this preparation is only for the unchanged no-later-actual-job boundary')
    require(certificate['direct_tool_terminal_collected'] is False
            and certificate['parent_exit_reobserved'] is False
            and certificate['admission_scope'] == 'independent_read_only_completed_auditor_only',
            'recovery scope')
    require(len(certificate['receipt_refs']) == 106, 'complete receipt chain')
    for p in (recipe['audit_directory'], recipe['outer_evidence_directory'], recipe['job_evidence']):
        require(not os.path.lexists(p), 'exclusive generation occupied: ' + p)
    if args.phase == 'verify':
        require(args.preflight_sha256 is None, 'unexpected preflight hash')
        require(not os.path.lexists(OUT), 'fresh root preparation directory')
        OUT.mkdir()
        pins = {}
        def add(path, sha):
            require(path not in pins or pins[path] == sha, 'input pin conflict')
            pins[path] = sha
        def refs(value):
            if type(value) is dict:
                if set(value) == {'path', 'sha256'}:
                    add(value['path'], value['sha256'])
                else:
                    for item in value.values(): refs(item)
            elif type(value) is list:
                for item in value: refs(item)
        for p, h in ((str(RECIPE), RECIPE_SHA), (str(SOURCE_REVIEW), SOURCE_REVIEW_SHA),
                     (str(CERT), CERT_SHA), (str(GUARD), GUARD_SHA),
                     (str(OUTER_LOADER), OUTER_LOADER_SHA),
                     (str(Path(__file__).resolve()), digest(__file__))): add(p, h)
        refs(outer_ref)
        refs(certificate)
        metadata_ref = certificate['root_metadata_observation']
        metadata = document(metadata_ref['path'], metadata_ref['sha256'])
        peer_ref = certificate['independent_recovery_review']
        peer = document(peer_ref['path'], peer_ref['sha256'])
        for mapping in (source_review['checked_files'], outer_review['checked_files'],
                        metadata['input_refs'], peer['checked_files'], recipe['fixed_input_pins_except_recipe']):
            for p, h in mapping.items(): add(p, h)
        refs(recipe['template_binder'])
        observations = {}
        # Finite pinned files only. The retained 145 MB raw log is hashed in chunks.
        for p, h in sorted(pins.items()):
            path = Path(p)
            require(path.is_absolute() and path.resolve(strict=True) == path
                    and path.stat().st_nlink == 1 and path.is_file(), 'canonical single-link input')
            before = path.stat()
            identity = (before.st_dev, before.st_ino, before.st_mode, before.st_nlink,
                        before.st_size, before.st_mtime_ns, before.st_ctime_ns)
            fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW)
            hasher = hashlib.sha256()
            def ident(st):
                return (st.st_dev, st.st_ino, st.st_mode, st.st_nlink,
                        st.st_size, st.st_mtime_ns, st.st_ctime_ns)
            try:
                require(ident(os.fstat(fd)) == identity, 'changed before read')
                while True:
                    chunk = os.read(fd, 1024 * 1024)
                    if not chunk: break
                    hasher.update(chunk)
                require(ident(os.fstat(fd)) == identity, 'changed during read')
            finally:
                os.close(fd)
            require(ident(path.stat()) == identity and hasher.hexdigest() == h, 'changed input/hash')
            observations[p] = {'sha256': h, 'bytes': before.st_size, 'identity': list(identity)}
        record = {'schema': 'hol_completed_audit_root_finite_preflight_v2', 'recorded_utc': stamp(),
                  'input_pins': pins, 'input_observations': observations, 'outer_source_review': outer_ref,
                  'all_jobs_since_recovery_listed': True, 'later_actual_jobs': [],
                  'proof_acceptance': False, 'full_port_complete': False}
        ref = write(OUT / 'finite-preflight.json', record)
        print(json.dumps({'preflight': ref, 'input_count': len(pins), 'actual_job_launched': False}))
        return
    require(args.preflight_sha256 is not None, 'exact root preflight hash required')
    preflight = document(OUT / 'finite-preflight.json', args.preflight_sha256)
    require(preflight['outer_source_review'] == outer_ref and preflight['later_actual_jobs'] == [],
            'preflight origin')
    pins = dict(preflight['input_pins'])
    pins[str(OUT / 'finite-preflight.json')] = args.preflight_sha256
    # Exact reviewed runner buffer, imported only for its memory sampling function.
    runner = recipe['runner']
    runner_bytes = read(runner['path'], runner['sha256'])
    ns = {'__name__': '_root_reviewed_memory_sampler', '__file__': runner['path']}
    exec(compile(runner_bytes, runner['path'], 'exec', dont_inherit=True, optimize=0), ns)
    memory = ns['memory_sample']()
    disk = shutil.disk_usage(ROOT)
    require(memory['effective_headroom_bytes'] >= 9 * 1024**3 and disk.free >= 4 * 1024**3,
            'root admission resource floor')
    resource_ref = write(OUT / 'fresh-root-resources.json', {
        'schema': 'hol_completed_audit_root_resources_v2', 'recorded_utc': stamp(),
        'memory': memory, 'disk_total_bytes': disk.total, 'disk_free_bytes': disk.free,
        'resource_policy': recipe['resource_policy'], 'proof_acceptance': False, 'full_port_complete': False})
    previous_absence = certificate['fresh_absence']
    old = document(previous_absence['path'], previous_absence['sha256'])
    leaders = old['leaders']
    require(len(leaders) == 230 and len({row['pgrp'] for row in leaders}) == 230, 'exact230 prior groups')
    try:
        absence = functions['scan_groups'](leaders)
    except functions['GroupScanRefusal'] as error:
        write(OUT / 'fresh-root-absence-failure.json', error.report)
        raise
    known_pids = certificate['all_known_launcher_pids']
    require(all(row['pid'] not in known_pids for row in absence['observations']), 'prior control PID present')
    absence.update(schema='hol_remaining100_completed_audit_root_absence_v2', leaders=leaders,
                   required_absent_pids=known_pids, proof_acceptance=False, full_port_complete=False)
    absence_ref = write(OUT / 'fresh-root-absence.json', absence)
    activation = {'schema': 'hol_remaining100_completed_audit_root_activation_v2', 'issuer': 'root',
        'one_shot': True, 'serial_slot_assigned': True, 'all_jobs_since_recovery_listed': True,
        'issued_utc': stamp(), 'recipe': {'path': str(RECIPE), 'sha256': RECIPE_SHA},
        'guard': recipe['guard'], 'root_source_review': {'path': str(SOURCE_REVIEW), 'sha256': SOURCE_REVIEW_SHA},
        'recovery_certificate': {'path': str(CERT), 'sha256': CERT_SHA},
        'baseline_activation': {'path': str(CLOUD / 'evidence/hol-remaining100-root-activation-v6/one-shot-gate.json'),
                                'sha256': '414133270176cb4ad1df0160b34c034083b4a2448847412aca60e5516b59d481'},
        'producer_plan': certificate['producer_plan'], 'fresh_absence': absence_ref,
        'resource_policy': recipe['resource_policy'], 'report': recipe['report'],
        'proof_acceptance': False, 'full_port_complete': False}
    activation_ref = write(OUT / 'one-shot-activation.json', activation)
    for ref in (resource_ref, absence_ref, activation_ref): pins[ref['path']] = ref['sha256']
    bindings = {'root_activation': activation_ref, 'root_recovery_certificate': {'path': str(CERT), 'sha256': CERT_SHA},
        'root_source_review': {'path': str(SOURCE_REVIEW), 'sha256': SOURCE_REVIEW_SHA},
        'independent_recovery_review': certificate['independent_recovery_review'],
        'producer_result': certificate['producer_result'], 'producer_ledger': certificate['producer_ledger'],
        'ordered_receipt_refs': certificate['receipt_refs'], 'late_bound_input_pins': pins}
    binder_ref = recipe['template_binder']
    binder = read(binder_ref['path'], binder_ref['sha256'])
    ns = {'__name__': '_root_retained_binder', '__file__': binder_ref['path']}
    exec(compile(binder, binder_ref['path'], 'exec', dont_inherit=True, optimize=0), ns)
    concrete = ns['instantiate'](recipe, bindings)
    concrete_ref = write(OUT / 'concrete.json', concrete)
    loader = read(OUTER_LOADER, OUTER_LOADER_SHA).decode('utf-8')
    argv = [recipe['python']['path'], '-I', '-B', '-c', loader,
            '--concrete', concrete_ref['path'], '--concrete-sha256', concrete_ref['sha256'],
            '--outer-source-review', outer_ref['path'], '--outer-source-review-sha256', outer_ref['sha256']]
    request = {'cmd': shlex.join(argv), 'workdir': str(ROOT), 'yield_time_ms': 1000, 'max_output_tokens': 16000}
    request_ref = write(OUT / 'exact-tool-launch-request.json', request)
    write(OUT / 'root-concrete-review.json', {
        'schema': 'hol_completed_audit_root_concrete_binding_review_v2', 'recorded_utc': stamp(),
        'activation': activation_ref, 'concrete': concrete_ref, 'outer_source_review': outer_ref,
        'exact_tool_request': request_ref, 'input_count': len(concrete['expected_input_sha256']),
        'receipt_count': len(bindings['ordered_receipt_refs']), 'resource_policy': recipe['resource_policy'],
        'guard_command_matches_frozen_prefix_and_activation': concrete['guard_command_argv'] ==
            [*recipe['guard_command_prefix'], '--activation', activation_ref['path'],
             '--activation-sha256', activation_ref['sha256']],
        'actual_job_launched': False, 'proof_acceptance': False, 'full_port_complete': False})
    print(json.dumps({'activation': activation_ref, 'concrete': concrete_ref, 'tool_request': request_ref,
                      'input_count': len(concrete['expected_input_sha256']), 'groups': len(leaders),
                      'memory': memory, 'disk_free_bytes': disk.free, 'actual_job_launched': False}))


if __name__ == '__main__':
    main()
