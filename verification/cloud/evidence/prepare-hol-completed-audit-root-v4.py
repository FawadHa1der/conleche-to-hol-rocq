"""Unexecuted source proposal: finite V4 source-input preparation, never a job launcher.

verify authenticates metadata and derives the complete old/later leader union.
activate observes fresh resources/processes and writes an inert exact request.
Root must separately collect/review both phases before dispatching that request.
"""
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
import stat

ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = ROOT / 'verification/cloud'
SELF = CLOUD / 'evidence/prepare-hol-completed-audit-root-v4.py'
SELF_LOADER = CLOUD / 'evidence/prepare-hol-completed-audit-root-v4-loader.py'
OUT = CLOUD / 'evidence/hol-remaining100-completed-audit-activation-v3'
GUARD = CLOUD / 'evidence/guard-hol-remaining100-completed-audit-v3.py'
GUARD_SHA = '78662532b88691c4624dbd4f79e421cf3078fb819d2d102100dd5e5a4738d902'
RECIPE = CLOUD / 'hol-remaining100-completed-audit-launch-recipe-v3.json'
RECIPE_SHA = '629332842e186ddaf4fd8f42878548f6e8ee55b94a97df2273356722f646862b'
SOURCE_REVIEW = CLOUD / 'hol-remaining100-completed-audit-root-source-review-v3.json'
OUTER_REVIEW = CLOUD / 'hol-remaining100-completed-audit-outer-root-source-review-v2.json'
CERT = CLOUD / 'evidence/hol-remaining100-reconnect-v2/root-recovered-session.json'
OUTER_LOADER = CLOUD / 'evidence/hol-remaining100-completed-audit-outer-source-v2/outer-exact-buffer-loader.py'
OUTER_LOADER_SHA = '38e5ddead97859c7c8b71c066e31a796307d248861032c13934fcb3ec30d83ae'
FAILED_COLLECTION = {'path': str(CLOUD / 'evidence/hol-remaining100-completed-audit-outer-v2/tool-terminal-collection.json'),
                     'sha256': '5ff47cbfba187a26c15d072b28b38f604526e638c869f8bca78b665990acfb0d'}
FAILED_RECEIPT = {'path': '/workspace/.proof-native/hol-remaining100-completed-audit-jobs-v2/20261210T145512-ecd6e02c54944364a6dca4eba4f90fd4/receipt.json',
                  'sha256': 'bb57155e92d574ea272015e2c90c6578989f5ab3f095dff1a4854f1a50e87f97'}
POLICY = {'timeout_seconds': 3600, 'rss_cap_bytes': 2147483648, 'reserve_bytes': 7516192768, 'sampling_seconds': 0.1}

# Exact, individually reviewed inert source bytes; never runtime/review records.
# Each document is retained/hash-checked before this table suppresses expansion.
OPAQUE_RETAINED_SOURCE = {'/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-completed-audit-failure-preservation-outer-source-v1/root-disposition-template.json': {'schema': 'hol_completed_audit_failure_preservation_outer_root_disposition_v1', 'sha256': '959de89c9953802fc465bd0cd244f0b99a619fce88f9b93d667e4e73e8ef4d8a'}, '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-completed-audit-failure-preservation-source-v1/freeze.json': {'schema': 'hol_completed_audit_failure_preservation_source_freeze_v1', 'sha256': 'f6cc550706041d0d28f7bf058240629e003b4f8b058874cfde63a2b52d2c8d46'}, '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-completed-audit-failure-preservation-source-v1/manifest.json': {'schema': 'hol_completed_audit_failure_preservation_source_manifest_v1', 'sha256': 'aa8420cf9126c0775c6aef43137a7aeb40e2e85a3c06a4adba7ed189fb0268c8'}, '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-completed-audit-portable-source-v1/root-disposition-template.json': {'schema': 'hol_completed_audit_portable_outer_root_disposition_v1', 'sha256': 'f4bfa26dd3e4a2fc7708d2dcd240adda15ff9a7c5b3ebdde01998e11368f71c1'}, '/workspace/conleche-to-hol-rocq/verification/cloud/hol-completed-audit-failure-preservation-source-v1.json': {'schema': 'hol_completed_audit_failure_preservation_source_candidate_v1', 'sha256': 'bb8eda533c3d546b53d966314fb6e40cf18f35269706760172157b6f6ad47115'}, '/workspace/conleche-to-hol-rocq/verification/cloud/hol-remaining100-completed-audit-source-candidate-v2.json': {'schema': 'hol_remaining100_completed_audit_source_candidate_v2', 'sha256': '1cae377acb21351f8b5881487b2121e10c165512cea3f21c59a6e9bf22d8c312'}}


def require(value, message):
    if not value:
        raise ValueError(message)


def stamp():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def same(left, right):
    return json.dumps(left, sort_keys=True, separators=(',', ':'), allow_nan=False) == json.dumps(right, sort_keys=True, separators=(',', ':'), allow_nan=False)


def strict_json(data):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, 'duplicate JSON key')
            result[key] = value
        return result
    def reject(value):
        raise ValueError('nonfinite JSON constant ' + value)
    return json.loads(data, object_pairs_hook=pairs, parse_constant=reject)


def ref(path, sha):
    path = str(path)
    require(Path(path).is_absolute() and str(Path(path)) == path and '..' not in Path(path).parts,
            'canonical absolute descriptor')
    require(type(sha) is str and re.fullmatch('[0-9a-f]{64}', sha) is not None, 'SHA256 required')
    return {'path': path, 'sha256': sha}


def write(path, value):
    data = (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + '\n').encode()
    with Path(path).open('xb') as stream:
        stream.write(data); stream.flush(); os.fsync(stream.fileno())
    return ref(path, hashlib.sha256(data).hexdigest())


def load_functions():
    source = _READ_CHECKED(GUARD, GUARD_SHA)
    tree = ast.parse(source)
    names = {'require', 'integer', 'timestamp', 'missing_collection_timestamp', 'regular_bytes',
             'reference', 'false_flags', 'leader', 'identity_key', 'parse_observation', 'GroupScanRefusal',
             'parse_fresh_proc_stat', 'scan_groups', 'exact', 'utc', 'regular_reference', 'validate_absence',
             'validate_missing_collection', 'validate_peer', 'verify_receipt', 'verify_later_jobs', 'validate_recovery'}
    nodes = [node for node in tree.body if isinstance(node, (ast.Assign, ast.AnnAssign)) or
             isinstance(node, (ast.FunctionDef, ast.ClassDef)) and node.name in names]
    require({node.name for node in nodes if isinstance(node, (ast.FunctionDef, ast.ClassDef))} == names,
            'complete selected guard functions')
    scope = {'__name__': '_root_selected_v3_guard_functions', '__file__': str(GUARD), 'Path': Path,
             'datetime': datetime, 'hashlib': hashlib, 'os': os, 're': re, 'stat': stat}
    exec(compile(ast.Module(body=nodes, type_ignores=[]), str(GUARD), 'exec', dont_inherit=True, optimize=0), scope)
    return scope


class FiniteMetadata:
    """One explicit finite pin union; JSON retained, other bytes stream-hashed."""
    def __init__(self, reader):
        self.reader = reader
        self.files, self.observations, self.documents = {}, {}, {}

    def add(self, path, sha):
        value = ref(path, sha)
        path = value['path']
        require(path not in self.files or self.files[path] == sha, 'input pin conflict: ' + path)
        self.files[path] = sha

    def merge(self, values):
        require(type(values) is dict, 'pin map required')
        for path, sha in values.items():
            self.add(path, sha)

    def capture(self, name):
        path, expected = Path(name), self.files[name]
        def identity(value):
            return (value.st_dev, value.st_ino, value.st_mode, value.st_nlink,
                    value.st_size, value.st_mtime_ns, value.st_ctime_ns)
        parents = {}
        for parent in reversed(path.parents):
            before = parent.lstat()
            require(stat.S_ISDIR(before.st_mode) and parent.resolve(strict=True) == parent, 'canonical input ancestor')
            parents[parent] = (before.st_dev, before.st_ino, before.st_mode, before.st_nlink)
        before = path.lstat(); initial = identity(before)
        require(stat.S_ISREG(before.st_mode) and before.st_nlink == 1 and path.resolve(strict=True) == path,
                'canonical single-link finite input')
        fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW)
        hasher = hashlib.sha256()
        try:
            require(identity(os.fstat(fd)) == initial, 'changed before finite read')
            while True:
                block = os.read(fd, 1024 * 1024)
                if not block:
                    break
                hasher.update(block)
            require(identity(os.fstat(fd)) == initial, 'changed during finite read')
        finally:
            os.close(fd)
        require(identity(path.lstat()) == initial and hasher.hexdigest() == expected, 'changed finite input/hash')
        for parent, old in parents.items():
            current = parent.lstat()
            require((current.st_dev, current.st_ino, current.st_mode, current.st_nlink) == old
                    and parent.resolve(strict=True) == parent, 'finite input ancestor changed')
        observed = {'sha256': expected, 'bytes': before.st_size, 'identity': list(initial)}
        require(name not in self.observations or self.observations[name] == observed, 'finite input identity changed')
        self.observations[name] = observed

    def file(self, path, sha):
        self.add(path, sha)
        name = str(path)
        if name not in self.observations:
            self.capture(name)
        return sha

    def json(self, path, sha):
        self.file(path, sha)
        name = str(path)
        if name not in self.documents:
            require(self.observations[name]['bytes'] <= 64 * 1024**2, 'finite JSON exceeds64MiB')
            data = self.reader(Path(name), sha)
            require(len(data) <= 64 * 1024**2, 'finite JSON grew beyond64MiB')
            self.documents[name] = strict_json(data)
        return self.documents[name]

    def document(self, value):
        require(type(value) is dict and set(value) == {'path', 'sha256'}, 'closed descriptor')
        return self.json(value['path'], value['sha256'])

    def finish(self):
        for name in sorted(self.files):
            self.capture(name)


def nested_refs(value):
    """Descriptors inside already-selected control records, never strings/maps."""
    result = []
    if type(value) is dict:
        if 'path' in value and 'sha256' in value:
            result.append(ref(value['path'], value['sha256']))
        for item in value.values():
            result.extend(nested_refs(item))
    elif type(value) is list:
        for item in value:
            result.extend(nested_refs(item))
    return result


def nested_control_maps(snapshot, value):
    """Only named hash maps in explicitly reached control records are merged."""
    if type(value) is dict:
        for key, item in value.items():
            if key in ('checked_files', 'input_refs', 'input_pins', 'late_bound_input_pins', 'expected_input_sha256'):
                if item is not None:
                    snapshot.merge(item)
            else:
                nested_control_maps(snapshot, item)
    elif type(value) is list:
        for item in value:
            nested_control_maps(snapshot, item)


def collect_later_inputs(snapshot, certificate, baseline_path):
    """Explicit later receipts/maps plus repository control-descriptor closure.

    Pinned .json files in source/input maps are not indiscriminately decoded.
    Old producer metadata is checked by validate_recovery; its artifact input
    map is not expanded here. The independent auditor retains that responsibility.
    """
    stop = {certificate[key]['path'] for key in ('original_session_start', 'missing_session_collection',
            'persisted_outer_outcome', 'source_launcher', 'producer_plan', 'producer_result', 'producer_ledger',
            'known_lower_bound', 'root_metadata_observation', 'independent_recovery_review')}
    stop.update(row['path'] for row in certificate['receipt_refs'])
    stop.add(str(baseline_path))
    queue = list(nested_refs(certificate)); visited = set()
    known = set(certificate['all_known_launcher_pids'])
    jobs = certificate['later_jobs']
    failed = [job for job in jobs if job['session_id'] == 82422]
    require(len(failed) == 1 and same(failed[0]['collection'], FAILED_COLLECTION)
            and same(failed[0]['receipt_refs'], [FAILED_RECEIPT]) and {12574, 12577} <= known,
            'known actual failed audit82422 omitted or replaced')
    for job in jobs:
        for key in ('collection', 'outcome', 'launch_start'):
            record = snapshot.document(job[key]); queue.extend(nested_refs(record))
            nested_control_maps(snapshot, record)
            for pid_key in ('launcher_pid', 'runner_pid', 'producer_pid'):
                if pid_key in record:
                    require(type(record[pid_key]) is int and record[pid_key] > 0 and record[pid_key] in known,
                            'known later control PID omitted')
        for receipt_ref in job['receipt_refs']:
            receipt = snapshot.document(receipt_ref)
            stop.add(receipt_ref['path'])
            attempt = Path(receipt_ref['path']).parent
            snapshot.merge(receipt['inputs'])
            snapshot.merge(receipt.get('outputs', {}))
            for name, sha in receipt['evidence_files'].items():
                require(Path(name).name == name and name not in ('.', '..'), 'nonlocal later evidence filename')
                snapshot.add(attempt / name, sha)
                if name == 'request.json':
                    request = snapshot.json(attempt / name, sha)
                    require(same(request['inputs'], receipt['inputs']), 'later request/receipt input map differs')
                    queue.extend(nested_refs(request))
            queue.extend(nested_refs(receipt))
    while queue:
        value = queue.pop()
        snapshot.add(value['path'], value['sha256'])
        path = Path(value['path'])
        if str(path) in visited or str(path) in stop:
            continue
        visited.add(str(path))
        # Only explicitly reached repository control JSON is decoded further.
        if path.suffix == '.json' and path.is_relative_to(CLOUD):
            control = snapshot.document(value)
            opaque = OPAQUE_RETAINED_SOURCE.get(value['path'])
            if opaque is not None:
                require(value['sha256'] == opaque['sha256'], 'exact inert source hash differs')
                require(type(control) is dict and control.get('schema') == opaque['schema'],
                        'exact inert source schema differs')
                continue
            require(value['sha256'] not in {item['sha256'] for item in OPAQUE_RETAINED_SOURCE.values()},
                    'exact inert source path differs')
            nested_control_maps(snapshot, control)
            queue.extend(nested_refs(control))
    return {'later_job_count': len(jobs), 'later_receipt_count': sum(len(job['receipt_refs']) for job in jobs),
            'later_session_ids': [job['session_id'] for job in jobs]}


def validate_reviews(recipe, source_ref, source, outer_ref, outer):
    require(source_ref['path'] == str(SOURCE_REVIEW) and outer_ref['path'] == str(OUTER_REVIEW), 'review path differs')
    require(source['schema'] == 'hol_remaining100_completed_audit_root_source_review_v3'
            and source['source_review_passed'] is True and source['blocking_findings'] == [], 'guard source review')
    require(set(outer) == set('schema issuer recorded_utc source_review_passed blocking_findings checked_files '
            'independent_source_review execution_authorization proof_acceptance full_port_complete'.split()), 'outer review keys')
    require(outer['schema'] == 'hol_remaining100_completed_audit_outer_root_source_review_v2' and outer['issuer'] == 'root'
            and outer['source_review_passed'] is True and outer['blocking_findings'] == [], 'outer source review')
    for review in (source, outer):
        require(all(review[key] is False for key in ('execution_authorization', 'proof_acceptance', 'full_port_complete')), 'source review authority')
        for value in (ref(RECIPE, RECIPE_SHA), ref(GUARD, GUARD_SHA)):
            require(review['checked_files'].get(value['path']) == value['sha256'], 'review source pin omitted')
    require(outer['checked_files'].get(source_ref['path']) == source_ref['sha256']
            and outer['checked_files'].get(str(OUTER_LOADER)) == OUTER_LOADER_SHA, 'outer review omitted guard review/loader')
    peer = outer['independent_source_review']
    require(type(peer) is dict and set(peer) == {'path', 'sha256'}
            and outer['checked_files'].get(peer['path']) == peer['sha256'], 'outer peer review pin omitted')
    for value in (recipe['template_binder'], recipe['runner']):
        require(outer['checked_files'].get(value['path']) == value['sha256'], 'outer binder/runner source pin omitted')
    for path, sha in recipe['pure_helper_pins'].items():
        require(source['checked_files'].get(path) == sha, 'guard review helper pin omitted')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('phase', choices=('verify', 'activate'))
    for name in ('guard-review', 'outer-review', 'recovery-certificate'):
        parser.add_argument('--' + name, required=True)
        parser.add_argument('--' + name + '-sha256', required=True)
    parser.add_argument('--preflight-sha256')
    args = parser.parse_args()
    require(globals().get('_OUTER_CHECKED_REF', {}).get('path') == str(SELF)
            and globals().get('_PREPARER_LOADER_REF', {}).get('path') == str(SELF_LOADER)
            and callable(globals().get('_READ_CHECKED')), 'checked exact-buffer preparer loader required')
    source_ref = ref(args.guard_review, args.guard_review_sha256)
    outer_ref = ref(args.outer_review, args.outer_review_sha256)
    cert_ref = ref(args.recovery_certificate, args.recovery_certificate_sha256)
    require(cert_ref['path'] == str(CERT), 'new recovery certificate path required')
    functions = load_functions(); read = functions['regular_bytes']
    snapshot = FiniteMetadata(read)
    recipe = snapshot.json(RECIPE, RECIPE_SHA)
    require(recipe['schema'] == 'hol_remaining100_completed_audit_launch_recipe_v3'
            and same(recipe['resource_policy'], POLICY), 'V3 recipe/resource policy')
    source, outer = snapshot.document(source_ref), snapshot.document(outer_ref)
    validate_reviews(recipe, source_ref, source, outer_ref, outer)
    certificate = snapshot.document(cert_ref)
    for path in (recipe['audit_directory'], recipe['outer_evidence_directory'], recipe['job_evidence']):
        require(not os.path.lexists(path), 'exclusive generation occupied: ' + path)
    if args.phase == 'verify':
        require(args.preflight_sha256 is None and not os.path.lexists(OUT), 'fresh root preparation directory')
        require(OUT.parent.resolve(strict=True) == OUT.parent, 'canonical preparation parent')
        OUT.mkdir()
        for value in (_OUTER_CHECKED_REF, _PREPARER_LOADER_REF, ref(GUARD, GUARD_SHA), ref(OUTER_LOADER, OUTER_LOADER_SHA)):
            snapshot.add(value['path'], value['sha256'])
        plan = snapshot.document(certificate['producer_plan'])
        context = functions['validate_recovery'](snapshot, certificate, plan, same, strict_json)
        metadata = snapshot.document(certificate['root_metadata_observation'])
        peer = snapshot.document(certificate['independent_recovery_review'])
        for mapping in (source['checked_files'], outer['checked_files'], metadata['input_refs'],
                        peer['checked_files'], recipe['fixed_input_pins_except_recipe']):
            snapshot.merge(mapping)
        snapshot.add(recipe['template_binder']['path'], recipe['template_binder']['sha256'])
        later = collect_later_inputs(snapshot, certificate, functions['BASE_GATE'])
        require(len(context['leaders']) == 124 + 106 + later['later_receipt_count'], 'derived full leader count')
        require(set(context['required_absent_pids']) == set(certificate['all_known_launcher_pids']), 'complete known PID union')
        snapshot.finish()
        record = {'schema': 'hol_completed_audit_root_finite_preflight_v3', 'recorded_utc': stamp(),
                  'input_pins': snapshot.files, 'input_observations': snapshot.observations,
                  'guard_source_review': source_ref, 'outer_source_review': outer_ref, 'recovery_certificate': cert_ref,
                  'recovery_context': context, 'all_known_launcher_pids': certificate['all_known_launcher_pids'],
                  'all_jobs_since_recovery_listed': True, 'later_actual_jobs': certificate['later_jobs'],
                  'later_summary': later, 'all_finite_inputs_reread_unchanged': True,
                  'proof_acceptance': False, 'full_port_complete': False}
        result = write(OUT / 'finite-preflight.json', record)
        print(json.dumps({'preflight': result, 'input_count': len(snapshot.files),
                          'groups': len(context['leaders']), 'later_jobs': later['later_job_count'], 'actual_job_launched': False}))
        return

    require(args.preflight_sha256 is not None, 'exact root preflight hash required')
    preflight_ref = ref(OUT / 'finite-preflight.json', args.preflight_sha256)
    preflight = snapshot.document(preflight_ref)
    require(preflight['schema'] == 'hol_completed_audit_root_finite_preflight_v3'
            and same(preflight['guard_source_review'], source_ref) and same(preflight['outer_source_review'], outer_ref)
            and same(preflight['recovery_certificate'], cert_ref) and same(preflight['later_actual_jobs'], certificate['later_jobs'])
            and preflight['all_jobs_since_recovery_listed'] is True and preflight['all_finite_inputs_reread_unchanged'] is True,
            'preflight origin/completeness differs')
    functions['false_flags'](preflight)
    known = preflight['all_known_launcher_pids']; leaders = preflight['recovery_context']['leaders']
    require(same(known, certificate['all_known_launcher_pids'])
            and len(leaders) == 124 + 106 + sum(len(job['receipt_refs']) for job in certificate['later_jobs']), 'derived lineage differs')
    old = snapshot.document(certificate['fresh_absence'])
    functions['validate_absence'](old, leaders, known, functions['timestamp'](old['started_utc']),
                                  functions['timestamp'](certificate['recorded_utc']), same)
    pins = dict(preflight['input_pins'])
    for value in (source_ref, outer_ref, cert_ref, ref(RECIPE, RECIPE_SHA), ref(GUARD, GUARD_SHA),
                  _OUTER_CHECKED_REF, _PREPARER_LOADER_REF):
        require(pins.get(value['path']) == value['sha256'], 'preflight source pin differs')
    pins[preflight_ref['path']] = preflight_ref['sha256']
    # Recheck the frozen finite generation before the fresh clock/resource boundary.
    require(set(preflight['input_observations']) == set(preflight['input_pins']), 'incomplete preflight observations')
    snapshot.merge(preflight['input_pins'])
    for name, observed in preflight['input_observations'].items():
        require(observed['sha256'] == pins[name]
                and (name not in snapshot.observations or snapshot.observations[name] == observed),
                'preflight observed identity differs')
        snapshot.observations[name] = observed
    snapshot.finish()
    # Retain all executable/binder/loader buffers before the fresh observations.
    runner = recipe['runner']; runner_bytes = read(runner['path'], runner['sha256'])
    binder_ref = recipe['template_binder']; binder_bytes = read(binder_ref['path'], binder_ref['sha256'])
    loader = read(OUTER_LOADER, OUTER_LOADER_SHA).decode('utf-8')
    namespace = {'__name__': '_root_reviewed_memory_sampler', '__file__': runner['path']}
    exec(compile(runner_bytes, runner['path'], 'exec', dont_inherit=True, optimize=0), namespace)
    memory = namespace['memory_sample'](); disk = shutil.disk_usage(ROOT)
    require(type(memory['effective_headroom_bytes']) is int and memory['effective_headroom_bytes'] >= 9 * 1024**3
            and disk.free >= 4 * 1024**3, 'root admission resource floor')
    resource_ref = write(OUT / 'fresh-root-resources.json', {'schema': 'hol_completed_audit_root_resources_v3',
        'recorded_utc': stamp(), 'memory': memory, 'disk_total_bytes': disk.total, 'disk_free_bytes': disk.free,
        'resource_policy': POLICY, 'proof_acceptance': False, 'full_port_complete': False})
    try:
        absence = functions['scan_groups'](leaders)
    except functions['GroupScanRefusal'] as error:
        write(OUT / 'fresh-root-absence-failure.json', error.report)
        raise
    present = [row for row in absence['observations'] if row['pid'] in known]
    if present:
        write(OUT / 'fresh-root-absence-failure.json', {'schema': 'hol_completed_audit_known_control_refusal_v3',
            'recorded_utc': stamp(), 'report': absence, 'known_controls_present': present,
            'proof_acceptance': False, 'full_port_complete': False})
        raise ValueError('prior control PID present')
    absence.update(schema='hol_remaining100_completed_audit_root_absence_v3', leaders=leaders,
                   required_absent_pids=known, proof_acceptance=False, full_port_complete=False)
    absence_ref = write(OUT / 'fresh-root-absence.json', absence)
    activation = {'schema': 'hol_remaining100_completed_audit_root_activation_v3', 'issuer': 'root',
        'one_shot': True, 'serial_slot_assigned': True, 'all_jobs_since_recovery_listed': True,
        'issued_utc': stamp(), 'recipe': ref(RECIPE, RECIPE_SHA), 'guard': recipe['guard'],
        'root_source_review': source_ref, 'recovery_certificate': cert_ref,
        'baseline_activation': ref(functions['BASE_GATE'], functions['BASE_GATE_SHA']),
        'producer_plan': certificate['producer_plan'], 'fresh_absence': absence_ref,
        'resource_policy': POLICY, 'report': recipe['report'], 'proof_acceptance': False, 'full_port_complete': False}
    activation_ref = write(OUT / 'one-shot-activation.json', activation)
    for value in (resource_ref, absence_ref, activation_ref): pins[value['path']] = value['sha256']
    bindings = {'root_activation': activation_ref, 'root_recovery_certificate': cert_ref,
        'root_source_review': source_ref, 'independent_recovery_review': certificate['independent_recovery_review'],
        'producer_result': certificate['producer_result'], 'producer_ledger': certificate['producer_ledger'],
        'ordered_receipt_refs': certificate['receipt_refs'], 'late_bound_input_pins': pins}
    namespace = {'__name__': '_root_retained_binder', '__file__': binder_ref['path']}
    exec(compile(binder_bytes, binder_ref['path'], 'exec', dont_inherit=True, optimize=0), namespace)
    concrete = namespace['instantiate'](recipe, bindings)
    concrete_ref = write(OUT / 'concrete.json', concrete)
    argv = [recipe['python']['path'], '-I', '-B', '-c', loader,
            '--concrete', concrete_ref['path'], '--concrete-sha256', concrete_ref['sha256'],
            '--outer-source-review', outer_ref['path'], '--outer-source-review-sha256', outer_ref['sha256']]
    request = {'cmd': shlex.join(argv), 'workdir': str(ROOT), 'yield_time_ms': 1000, 'max_output_tokens': 16000}
    request_ref = write(OUT / 'exact-tool-launch-request.json', request)
    write(OUT / 'root-concrete-review.json', {'schema': 'hol_completed_audit_root_concrete_binding_review_v3',
        'recorded_utc': stamp(), 'activation': activation_ref, 'concrete': concrete_ref,
        'guard_source_review': source_ref, 'outer_source_review': outer_ref, 'recovery_certificate': cert_ref,
        'exact_tool_request': request_ref, 'input_count': len(concrete['expected_input_sha256']),
        'receipt_count': len(bindings['ordered_receipt_refs']), 'leader_count': len(leaders),
        'later_session_ids': preflight['later_summary']['later_session_ids'], 'resource_policy': POLICY,
        'guard_command_matches_frozen_prefix_and_activation': concrete['guard_command_argv'] ==
            [*recipe['guard_command_prefix'], '--activation', activation_ref['path'], '--activation-sha256', activation_ref['sha256']],
        'actual_job_launched': False, 'proof_acceptance': False, 'full_port_complete': False})
    print(json.dumps({'activation': activation_ref, 'concrete': concrete_ref, 'tool_request': request_ref,
                      'input_count': len(concrete['expected_input_sha256']), 'groups': len(leaders),
                      'memory': memory, 'disk_free_bytes': disk.free, 'actual_job_launched': False}))


if __name__ == '__main__':
    main()
