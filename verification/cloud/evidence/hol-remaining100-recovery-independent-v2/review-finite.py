"""Independent finite metadata review; no proof, archive decoder or host scan.

Only the explicit observation's 977 pins plus the three exact root controls
and this source may be read. Original receipt input/output maps are compared
as metadata, never followed. Reviewed guard metadata validators are reused
from one retained buffer; no guard/preparer/observer/auditor main is executed.
"""
from pathlib import Path
import ast
import base64
import copy
import datetime
import hashlib
import json
import os
import re
import stat
import traceback

C = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
E = C / 'evidence'
D = E / 'hol-remaining100-recovery-independent-v2'
OBS = E / 'hol-remaining100-reconnect-v2/derivation-observation.json'
OBS_SHA = 'bd5a6c413966666310d843dd98ec4077ef0e11b47d8cce3a395051e6ced6705c'
COL = E / 'hol-reconnect-observer-tool-collection-v3.json'
COL_SHA = '8c4c778142356a706ccedbfb57be1ddc20f6a50c5eb204f7bfccbbcdf0ad409c'
CLEAR = C / 'hol-completed-audit-root-preparer-root-source-review-v4.json'
CLEAR_SHA = '6109f8b510558f651a7dfec7073923e9b73b6293016fa59c693add3f8138b37f'
GUARD = E / 'guard-hol-remaining100-completed-audit-v3.py'
GUARD_SHA = '78662532b88691c4624dbd4f79e421cf3078fb819d2d102100dd5e5a4738d902'
PREP = E / 'prepare-hol-completed-audit-root-v4.py'
PREP_SHA = '235348cee54bffb1592450097ebe2b42937d2d5bbd1fc6f51a1358639c7124ef'
ALLOW = {str(OBS): OBS_SHA, str(COL): COL_SHA, str(CLEAR): CLEAR_SHA}
CHECKS, DECODED, INITIAL, FINAL, MEMBERS = [], {}, {}, {}, {}

def need(value, message):
    if not value:
        raise ValueError(message)

def check(name, value):
    need(value, name)
    CHECKS.append(name)

def same(a, b):
    return json.dumps(a, sort_keys=True, separators=(',', ':'), allow_nan=False) == json.dumps(b, sort_keys=True, separators=(',', ':'), allow_nan=False)

def strict(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            need(key not in result, 'duplicate JSON key')
            result[key] = value
        return result
    def reject(value):
        raise ValueError('nonfinite JSON constant: ' + value)
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=reject)

def identity(st):
    return [st.st_dev, st.st_ino, st.st_mode, st.st_nlink, st.st_size, st.st_mtime_ns, st.st_ctime_ns]

def stream(path, digest, retain=False):
    name = str(path)
    need(ALLOW.get(name) == digest, 'outside exact finite authorization: ' + name)
    p = Path(name)
    need(p.is_absolute() and str(p) == name and '..' not in p.parts, 'noncanonical finite path')
    parents = {}
    for parent in reversed(p.parents):
        st = parent.lstat()
        need(stat.S_ISDIR(st.st_mode) and parent.resolve(strict=True) == parent, 'aliased finite ancestor')
        parents[parent] = (st.st_dev, st.st_ino, st.st_mode, st.st_nlink)
    before = p.lstat(); ident = identity(before)
    need(stat.S_ISREG(before.st_mode) and before.st_nlink == 1 and p.resolve(strict=True) == p, 'not canonical single-link finite file')
    need(not retain or before.st_size <= 64 * 1024**2, 'selected JSON/source exceeds64MiB')
    fd = os.open(p, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW)
    h, chunks = hashlib.sha256(), []
    try:
        need(identity(os.fstat(fd)) == ident, 'file changed before read')
        while True:
            block = os.read(fd, 1024 * 1024)
            if not block:
                break
            h.update(block)
            if retain:
                chunks.append(block)
        need(identity(os.fstat(fd)) == ident, 'file changed during read')
    finally:
        os.close(fd)
    need(identity(p.lstat()) == ident and h.hexdigest() == digest, 'file/hash changed: ' + name)
    for parent, old in parents.items():
        st = parent.lstat()
        need((st.st_dev, st.st_ino, st.st_mode, st.st_nlink) == old and parent.resolve(strict=True) == parent,
             'finite ancestor changed')
    observed = {'bytes': before.st_size, 'identity': ident, 'sha256': digest}
    if name in INITIAL:
        need(observed == INITIAL[name], 'finite identity changed since initial pass: ' + name)
    return (b''.join(chunks) if retain else None), observed

def document(value):
    need(type(value) is dict and set(value) == {'path', 'sha256'}, 'closed metadata descriptor')
    raw, _ = stream(value['path'], value['sha256'], True)
    DECODED[value['path']] = value['sha256']
    return strict(raw)

def pin(path):
    return {'path': str(path), 'sha256': ALLOW[str(path)]}

class Snapshot:
    def __init__(self):
        self.files = {}
    def add(self, path, digest):
        name = str(path)
        need(ALLOW.get(name) == digest, 'selected metadata pin outside fixed whitelist: ' + name)
        self.files[name] = digest
    def merge(self, mapping):
        need(type(mapping) is dict, 'exact pin map required')
        for name, digest in mapping.items():
            self.add(name, digest)
    def file(self, path, digest):
        self.add(path, digest)
        stream(path, digest)
    def json(self, path, digest):
        self.add(path, digest)
        return document({'path': str(path), 'sha256': digest})
    def document(self, value):
        return self.json(value['path'], value['sha256'])

def membership(path, expected):
    path = Path(path)
    st = path.lstat()
    need(stat.S_ISDIR(st.st_mode) and path.resolve(strict=True) == path, 'canonical metadata directory')
    names = sorted(p.name for p in path.iterdir())
    need(names == sorted(expected), 'exact metadata directory membership: ' + str(path))
    after = path.lstat()
    need((st.st_dev, st.st_ino, st.st_mode, st.st_nlink, st.st_mtime_ns, st.st_ctime_ns) ==
         (after.st_dev, after.st_ino, after.st_mode, after.st_nlink, after.st_mtime_ns, after.st_ctime_ns),
         'metadata directory changed while enumerating')
    MEMBERS[str(path)] = names

def receipt_check(ref, row=None, expected=None):
    receipt = document(ref)
    attempt = Path(ref['path']).parent
    evidence = receipt['evidence_files']
    need(type(evidence) is dict and all(Path(n).name == n and n not in ('.', '..') for n in evidence), 'local evidence names')
    membership(attempt, [*evidence, 'receipt.json'])
    for name, digest in evidence.items():
        need(ALLOW.get(str(attempt / name)) == digest, 'raw evidence omitted from observation')
    request = document({'path': str(attempt / 'request.json'), 'sha256': evidence['request.json']})
    for key in ('command', 'cwd', 'inputs', 'expected_outputs', 'executable', 'runner_sha256', 'policy', 'started_utc'):
        need(same(request[key], receipt[key]), 'request/receipt differs: ' + key)
    need(request['status'] == 'not_started' and request['exit_code'] is None and request['failure'] is None,
         'request initial status differs')
    for item in (receipt, request):
        need(item['proof_acceptance'] is False and item['full_port_complete'] is False,
             'receipt/request proof scope changed')
    if row is not None:
        for key in ('command', 'cwd', 'executable', 'outputs', 'runner_sha256', 'status'):
            need(same(row[key], receipt[key]), 'producer row/receipt differs: ' + key)
        need(hashlib.sha256(json.dumps(receipt['inputs'], sort_keys=True, separators=(',', ':')).encode()).hexdigest() == row['inputs_sha256'],
             'producer row input-map digest differs')
        need(row['attempt'] == str(attempt) and row['receipt_sha256'] == ref['sha256'], 'producer receipt descriptor differs')
        need(row['label'] == expected['label'] and same(row['command'], expected['command']), 'producer recipe command differs')
        need(set(receipt['outputs']) == set(receipt['expected_outputs']), 'producer output metadata differs')
        need(set(evidence) == {'admission.json', 'command.log', 'final-memory.json', 'request.json', 'samples.jsonl'}, 'original evidence count differs')
    CHECKS.append('complete-receipt-request-metadata:' + ref['path'])
    return receipt

def main():
    observation = document(pin(OBS))
    expected_keys = set('actual_later_jobs_guard_validated actual_receipt_parents_match_recorded_runners admission_scope all_finite_inputs_reread_unchanged all_known_launcher_pids all_later_jobs_listed direct_tool_terminal_collected full_port_complete independent_preservation_review input_observations input_pins issuer last_actual_collection_utc later_jobs leaders new_certificate new_independent15_key_review new_post_review_absence old_certificate original106_and_known8_guard_validated original_root_metadata_observation parent_exit_reobserved preservation_root_acceptance proof_acceptance recorded_utc schema source_review'.split())
    check('closed-derivation-observation', set(observation) == expected_keys)
    check('root-derivation-schema', observation['schema'] == 'hol_remaining100_reconnect_root_derivation_observation_v2' and observation['issuer'] == 'root')
    for key in ('direct_tool_terminal_collected', 'parent_exit_reobserved', 'proof_acceptance', 'full_port_complete'):
        check('false-derivation:' + key, observation[key] is False)
    for key in ('new_certificate', 'new_independent15_key_review', 'new_post_review_absence'):
        check('unset-runtime-anchor:' + key, observation[key] is None)
    for key in ('actual_later_jobs_guard_validated', 'actual_receipt_parents_match_recorded_runners', 'all_finite_inputs_reread_unchanged', 'all_later_jobs_listed', 'original106_and_known8_guard_validated'):
        check('observation-claim:' + key, observation[key] is True)
    check('audit-only-scope', observation['admission_scope'] == 'independent_read_only_completed_auditor_only')
    pins = observation['input_pins']
    check('exact977-observation-coverage', type(pins) is dict and len(pins) == 977 and set(pins) == set(observation['input_observations']))
    for path, digest in pins.items():
        need(type(path) is str and Path(path).is_absolute() and str(Path(path)) == path and '..' not in Path(path).parts,
             'noncanonical observed path')
        need(type(digest) is str and re.fullmatch('[0-9a-f]{64}', digest), 'observed digest shape')
        need(path not in ALLOW or ALLOW[path] == digest, 'root control hash conflict')
        ALLOW[path] = digest
    source = Path(__file__).resolve(strict=True)
    ALLOW[str(source)] = hashlib.sha256(source.read_bytes()).hexdigest()
    for path, digest in sorted(ALLOW.items()):
        _, current = stream(path, digest)
        INITIAL[path] = current
        if path in pins:
            need(current == observation['input_observations'][path], 'root observation identity/hash coverage differs: ' + path)
    CHECKS.append('initial-full-stream-rehash-and-root-identity-agreement')
    collection = document(pin(COL))
    check('metadata-observer-tool-session', collection['start_tool_result']['session_id'] == collection['collection_tool_args']['session_id'] == 44502 and collection['terminal_tool_result']['exit_code'] == 0)
    actual_output = strict(collection['terminal_tool_result']['output'])
    check('collected-observation-descriptor', actual_output['observation'] == str(OBS) and actual_output['sha256'] == OBS_SHA and actual_output['files'] == 977 and actual_output['leaders'] == 233 and actual_output['pids'] == observation['all_known_launcher_pids'])
    check('metadata-observer-no-proof-or-certificate', collection['certificate_issued'] is False and collection['proof_acceptance'] is False and collection['full_port_complete'] is False and actual_output['actual_proof_or_archive_job_started'] is False and actual_output['certificate_issued'] is False)
    clearance = document(pin(CLEAR))
    check('exact-v4-preparer-root-clearance', clearance['source_review_passed'] is True and clearance['blocking_findings'] == [] and clearance['checked_files'][str(PREP)] == PREP_SHA)
    # Select only metadata validators, never current host/resource functions.
    names = {'require', 'integer', 'timestamp', 'missing_collection_timestamp', 'reference', 'false_flags', 'leader',
             'identity_key', 'parse_observation', 'exact', 'regular_reference', 'validate_absence',
             'validate_missing_collection', 'validate_peer', 'verify_receipt', 'verify_later_jobs', 'validate_recovery'}
    guard_raw, _ = stream(GUARD, GUARD_SHA, True)
    selected = [n for n in ast.parse(guard_raw).body if isinstance(n, ast.Assign) or isinstance(n, ast.FunctionDef) and n.name in names]
    check('exact-selected-metadata-functions', {n.name for n in selected if isinstance(n, ast.FunctionDef)} == names)
    guard = {'Path': Path, 'datetime': datetime, 'hashlib': hashlib, 'os': os, 're': re, 'stat': stat}
    exec(compile(ast.Module(body=selected, type_ignores=[]), str(GUARD), 'exec'), guard)
    snap = Snapshot()
    old = document(observation['old_certificate'])
    plan = document(old['producer_plan'])
    context = guard['validate_recovery'](snap, old, plan, same, strict)
    check('old-certificate-no-later-jobs', old['later_jobs'] == [] and len(context['leaders']) == 230)
    check('fixed-original-metadata-anchor', same(observation['original_root_metadata_observation'], old['root_metadata_observation']))
    result = document(old['producer_result'])
    metadata = document(old['root_metadata_observation'])
    need(len(result['commands']) == len(plan['recipe']) == len(old['receipt_refs']) == 106, 'exact original106 count')
    attempts = [Path(r['path']).parent for r in old['receipt_refs']]
    need(len(set(attempts)) == 106 and len({p.parent for p in attempts}) == 1, 'original106 unique attempt directories')
    membership(attempts[0].parent, [p.name for p in attempts])
    original = []
    previous = guard['timestamp'](document(old['persisted_outer_outcome'])['started_utc'])
    for ref, row, expected in zip(old['receipt_refs'], result['commands'], plan['recipe']):
        receipt = receipt_check(ref, row, expected)
        need(previous <= guard['timestamp'](receipt['started_utc']) <= guard['timestamp'](receipt['finished_utc']), 'serial original receipt chronology')
        previous = guard['timestamp'](receipt['finished_utc']); original.append(receipt)
    lower = document(old['known_lower_bound'])
    check('known8-first-immutable-subset', len(lower['command_receipts']) == 8 and all(
        all(same(known[key], row[key]) for key in ('path', 'sha256', 'command', 'leader', 'started_utc', 'finished_utc'))
        for known, row in zip(lower['command_receipts'], metadata['ordered_command_receipts'][:8])))
    jobs = observation['later_jobs']
    check('exact-three-known-later-sessions', [job['session_id'] for job in jobs] == [82422, 52489, 11972])
    leaders = copy.deepcopy(context['leaders'])
    derived_pids = set(old['all_known_launcher_pids'])
    later_details = []
    for job in jobs:
        start, outcome = document(job['launch_start']), document(job['outcome'])
        for item in (start, outcome):
            for key in ('launcher_pid', 'runner_pid', 'producer_pid'):
                if key in item:
                    need(type(item[key]) is int and item[key] > 0, 'recorded later control PID')
                    derived_pids.add(item[key])
        need(start['launcher_pid'] == outcome['launcher_pid'], 'later start/outcome launcher differs')
        ident = start['launcher_process_identity']
        raw = ident.get('raw_proc_stat', ident.get('raw_stat'))
        prefix, _, tail = raw.rstrip('\n').rpartition(') ')
        pid, _, comm = prefix.partition(' ('); fields = tail.split()
        need(int(pid) == ident['pid'] == start['launcher_pid'] and int(fields[1]) == ident['parent_pid']
             and int(fields[2]) == ident.get('process_group', ident.get('pgrp'))
             and int(fields[3]) == ident['session'] and int(fields[19]) == ident['start_ticks'], 'later retained launcher raw identity differs')
        combined = outcome['runner_combined_output']
        need(set(combined) == {'byte_count', 'data', 'encoding', 'exists', 'path', 'sha256'} and combined['encoding'] == 'base64' and combined['exists'] is True, 'complete combined-output descriptor')
        raw_output = base64.b64decode(combined['data'], validate=True)
        need(len(raw_output) == combined['byte_count'] and hashlib.sha256(raw_output).hexdigest() == combined['sha256']
             and ALLOW.get(combined['path']) == combined['sha256'] and INITIAL[combined['path']]['bytes'] == len(raw_output), 'complete combined output bytes differ')
        need(len(job['receipt_refs']) == 1, 'known later single receipt count')
        receipt = receipt_check(job['receipt_refs'][0])
        need(receipt['leader']['ppid'] == outcome['runner_pid'], 'later command parent differs from actual runner')
        derived_pids.add(receipt['leader']['ppid'])
        need(receipt['exit_code'] == outcome['runner_exit_code'] == outcome['outer_exit_code'] == (1 if job['session_id'] == 82422 else 0), 'known later collected exit outcome differs')
        for mapping in (receipt['inputs'], receipt.get('outputs', {})):
            for path, digest in mapping.items():
                need(ALLOW.get(path) == digest, 'later actual IO pin outside full observed closure')
        if 'receipt_refs' in outcome:
            need(same(outcome['receipt_refs'], job['receipt_refs']), 'later outcome receipt list differs')
        later_details.append({'session_id': job['session_id'], 'receipt': job['receipt_refs'][0],
                              'exit_code': receipt['exit_code'], 'leader': receipt['leader'],
                              'launcher_pid': outcome['launcher_pid'], 'runner_pid': outcome['runner_pid'],
                              'complete_combined_output_bytes': len(raw_output)})
    last = guard['verify_later_jobs'](snap, jobs, guard['timestamp'](old['recorded_utc']), leaders, list(derived_pids), same, strict)
    check('complete233-leader-equality', len(leaders) == 233 and same(leaders, observation['leaders']) and len({(r['pid'], r['pgrp'], r['start_ticks']) for r in leaders}) == 233 and len({r['pgrp'] for r in leaders}) == 233)
    check('canonical14-control-union', len(derived_pids) == 14 and sorted(derived_pids) == observation['all_known_launcher_pids'])
    check('latest-actual-collection', last.isoformat() == observation['last_actual_collection_utc'] and last <= guard['timestamp'](observation['recorded_utc']))
    accepted = document(observation['preservation_root_acceptance'])
    peer = document(observation['independent_preservation_review'])
    check('preservation-root-and-independent-review', accepted['preservation_accepted'] is True and accepted['blocking_findings'] == [] and peer['review_passed'] is True and peer['blocking_findings'] == [] and same(accepted['independent_actual_review'], observation['independent_preservation_review']) and peer['actual_guarded_archive_decoder_session'] == 11972)
    for record in (accepted, peer):
        need(record['proof_acceptance'] is False and record['full_port_complete'] is False and record['usable_as_origin'] is False,
             'preservation review scope differs')
        for path, digest in record['checked_files'].items():
            need(pins.get(path) == digest, 'preservation input omitted from observation')
    check('preservation-no-new-proof-acceptance', accepted['accepted_HOL_replay_units_unchanged'] == peer['accepted_HOL_replay_units_unchanged'] == 242 and accepted['auditor_or_compiler_admission_authorized'] is False and peer['compiler_or_auditor_admission_authorized'] is False)
    absence_ref = peer['final_historical_absence']
    historical = document({'path': absence_ref['path'], 'sha256': absence_ref['sha256']})
    check('historical233-and14-metadata-only', same(historical['leaders'], leaders) and same(historical['all_known_launcher_pids'], sorted(derived_pids)))
    # All six opaque source buffers are independently fully hashed as ordinary
    # finite leaves; we do not invoke the traversal or interpret their fields.
    for path, member_names in list(MEMBERS.items()):
        membership(path, member_names)
    for path, digest in sorted(ALLOW.items()):
        _, FINAL[path] = stream(path, digest)
    check('final-full-stream-rehash-and-identity-equality', same(INITIAL, FINAL))
    check('all977-pins-plus-exact-controls-covered', set(pins) <= set(FINAL) and set(FINAL) == set(ALLOW))
    detail = {'schema': 'hol_remaining100_independent_recovery_metadata_checks_v2',
              'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(), 'review_passed': True,
              'blocking_findings': [], 'checks': CHECKS, 'check_count': len(CHECKS),
              'observation': pin(OBS), 'root_metadata_observation': old['root_metadata_observation'],
              'checked_files': dict(ALLOW), 'declared_observation_pin_count': 977,
              'independently_hashed_file_count': len(FINAL), 'distinct_bytes_hashed_each_pass': sum(v['bytes'] for v in FINAL.values()),
              'decoded_metadata': DECODED, 'directory_memberships': MEMBERS,
              'original_receipt_count': 106, 'known_lower_bound_count': 8, 'later_jobs': later_details,
              'leader_count': 233, 'all_known_launcher_pids': sorted(derived_pids),
              'guard_source': pin(GUARD), 'reused_guard_metadata_functions': sorted(names),
              'independent_command_reexecution': False, 'archive_decoding_or_artifact_interpretation': False,
              'current_process_resource_lock_or_activation_access': False,
              'direct_tool_terminal_collected': False, 'parent_exit_reobserved': False,
              'proof_acceptance': False, 'full_port_complete': False}
    # The main exact15-key review is written only after root-facing collection
    # of this check result. No certificate or fresh absence is created here.
    write(D / 'hash-observations.json', {'schema': 'hol_remaining100_independent_double_stream_hashes_v2', 'initial': INITIAL, 'final': FINAL, 'proof_acceptance': False, 'full_port_complete': False})
    write(D / 'actual-check-result.json', detail)
    print(json.dumps({'passed': True, 'checks': len(CHECKS), 'input_files': len(FINAL), 'observed_pins': 977,
                      'original_receipts': 106, 'later_receipts': 3, 'leaders': 233, 'pids': 14,
                      'result': str(D / 'actual-check-result.json'), 'proof_acceptance': False, 'full_port_complete': False}))

def write(path, value):
    data = (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + '\n').encode()
    with path.open('xb') as stream_out:
        stream_out.write(data); stream_out.flush(); os.fsync(stream_out.fileno())

if __name__ == '__main__':
    try:
        main()
    except Exception as error:
        write(D / 'failed-review-attempt1.json', {'schema': 'hol_remaining100_finite_metadata_review_failure_v2',
              'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
              'error': type(error).__name__ + ': ' + str(error), 'traceback': traceback.format_exc(),
              'completed_checks': CHECKS, 'decoded_metadata': DECODED,
              'proof_acceptance': False, 'full_port_complete': False})
        raise
