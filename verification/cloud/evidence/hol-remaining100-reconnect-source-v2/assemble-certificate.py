"""Inert pure field assembler. No I/O, observation, issuance or acceptance.

Root must authenticate all inputs and use the frozen guard recovery functions
before and after assembly, plus independent review and fresh actual absence.
This function does not replace those checks and must never be called on guesses.
"""
import copy
import datetime
import hashlib
import json
import re

OLD_CERT_SHA = 'd35e0aa7f00d6bd836e198d690e8d5e52d6a7ae5a7e1ff8493473bcac0576dea'
CLOUD = '/workspace/conleche-to-hol-rocq/verification/cloud'
KNOWN = {
    82422: {
        'collection': {'path': CLOUD + '/evidence/hol-remaining100-completed-audit-outer-v2/tool-terminal-collection.json',
                       'sha256': '5ff47cbfba187a26c15d072b28b38f604526e638c869f8bca78b665990acfb0d'},
        'outcome': {'path': CLOUD + '/evidence/hol-remaining100-completed-audit-outer-v2/outer-outcome.json',
                    'sha256': 'f856d841ad1e510da79d15e4b58c116ced5c980e74b5ce1306c71b4427716683'},
        'launch_start': {'path': CLOUD + '/evidence/hol-remaining100-completed-audit-outer-v2/launch-start.json',
                         'sha256': '557a153d75d2003584effbbc10cebc59319ff377bb2af4747fdb3c8aa205a54c'},
        'receipt_refs': [{'path': '/workspace/.proof-native/hol-remaining100-completed-audit-jobs-v2/20261210T145512-ecd6e02c54944364a6dca4eba4f90fd4/receipt.json',
                          'sha256': 'bb57155e92d574ea272015e2c90c6578989f5ab3f095dff1a4854f1a50e87f97'}]},
    52489: {
        'collection': {'path': CLOUD + '/evidence/hol-completed-audit-failure-preservation-root-launch-v1/tool-terminal-collection.json',
                       'sha256': '10538a59ab3ca7b5bc2a76c7485ed72c0d7b8f624337feef252bb0f4033d07fe'},
        'outcome': {'path': CLOUD + '/evidence/hol-completed-audit-failure-preservation-outer-v1/outer-outcome.json',
                    'sha256': '7331b4ec173eb1c7f6aa8cb6b4be44dec8009c232d73d93ad9bd24c827aabf63'},
        'launch_start': {'path': CLOUD + '/evidence/hol-completed-audit-failure-preservation-outer-v1/launch-start.json',
                         'sha256': 'a97903ccc9fa55038b58f70c29871b6af0009cb0fe5df2f7f9ebf54caafec2c1'},
        'receipt_refs': [{'path': '/workspace/.proof-native/hol-completed-audit-failure-preservation-jobs-v1/20261210T154116-d8c0b8b115da4629b9f46a6419734f65/receipt.json',
                          'sha256': 'de0923d5feefd8215b14a099ac351b46538acba8ef63f82857f2e16ffde5e079'}]},
    11972: {
        'receipt_refs': [{'path': '/workspace/.proof-native/hol-completed-audit-portable-jobs-v1/20261210T155438-0c42a9eadb9d4e098713fa4c7b4505dd/receipt.json',
                          'sha256': '5a704b30d19696188f5316b40059933541568ba370fb1323ca7bdc2594b48c59'}]}}
KNOWN_CONTROLS = {12574, 12577, 19626, 19629, 21612, 21615}
FIELDS = set('''schema issuer session_id recorded_utc original_session_start missing_session_collection
 persisted_outer_outcome source_launcher producer_plan producer_result producer_ledger receipt_refs
 known_lower_bound root_metadata_observation independent_recovery_review fresh_absence
 direct_tool_terminal_collected parent_exit_reobserved all_recorded_commands_terminal
 receipt_exit_codes_all_zero admission_scope all_later_jobs_listed later_jobs
 all_known_launcher_pids proof_acceptance full_port_complete'''.split())
JOB_FIELDS = set('''session_id collection outcome launch_start receipt_refs all_command_receipts_listed
 unrecorded_child_group_identity'''.split())


def require(value, message):
    if not value:
        raise ValueError(message)


def descriptor(value):
    require(type(value) is dict and set(value) == {'path', 'sha256'}, 'closed descriptor required')
    require(type(value['path']) is str and value['path'].startswith('/')
            and not any(part in ('', '.', '..') for part in value['path'].split('/')[1:]), 'canonical absolute path')
    require(type(value['sha256']) is str and re.fullmatch('[0-9a-f]{64}', value['sha256']), 'SHA256 required')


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


def control_pids(old_pids, later_records):
    """Metadata supplied after root authentication; never scan or infer host ancestors."""
    require(all(type(pid) is int and pid > 0 for pid in old_pids), 'old control PID list')
    result = set(old_pids)
    for record in later_records:
        for obj in (record['launch_start'], record['outcome']):
            for name in ('launcher_pid', 'runner_pid', 'producer_pid'):
                if name in obj:
                    pid = obj[name]
                    require(type(pid) is int and pid > 0, 'recorded control PID')
                    result.add(pid)
        for receipt in record['receipts']:
            # The reviewed linux_job source creates each leader as its own child.
            pid = receipt['leader']['ppid']
            require(type(pid) is int and pid > 0, 'recorded command-parent PID')
            result.add(pid)
    require(KNOWN_CONTROLS <= result, 'known later-job controls missing')
    return sorted(result)


def assemble(old_certificate_bytes, later_jobs, known_control_pids,
             new_peer_ref, fresh_absence_ref, recorded_utc, verified_split_session_id):
    require(type(old_certificate_bytes) is bytes
            and hashlib.sha256(old_certificate_bytes).hexdigest() == OLD_CERT_SHA, 'exact original certificate bytes required')
    old = strict_json(old_certificate_bytes)
    require(set(old) == FIELDS and old['schema'] == 'hol_remaining100_root_recovered_session_v1'
            and old['issuer'] == 'root' and old['session_id'] == 42729 and old['later_jobs'] == [], 'original certificate identity')
    require(type(later_jobs) is list and len(later_jobs) >= 3,
            'complete finite history must include known audit/preservation plus actual verification/split')
    sessions = []
    for job in later_jobs:
        require(type(job) is dict and set(job) == JOB_FIELDS, 'later-job fields')
        require(type(job['session_id']) is int and job['session_id'] > 0, 'actual later session required')
        sessions.append(job['session_id'])
        require(job['all_command_receipts_listed'] is True and job['unrecorded_child_group_identity'] is False,
                'complete known child evidence required')
        require(type(job['receipt_refs']) is list and bool(job['receipt_refs']), 'no zero-command substitution')
        for value in [job['collection'], job['outcome'], job['launch_start'], *job['receipt_refs']]:
            descriptor(value)
    require(sessions[:3] == [82422, 52489, 11972] and len(sessions) == len(set(sessions)) and 42729 not in sessions,
            'known ordered lower bounds or unique later sessions differ')
    require(type(verified_split_session_id) is int and verified_split_session_id == 11972 and verified_split_session_id in sessions[2:],
            'actual independently reviewed verification/split session required')
    for job in later_jobs[:3]:
        for key, value in KNOWN[job['session_id']].items():
            require(job[key] == value, 'known actual later-job anchor changed')
    descriptor(new_peer_ref); descriptor(fresh_absence_ref)
    require(new_peer_ref != old['independent_recovery_review'] and fresh_absence_ref != old['fresh_absence'], 'fresh review/absence required')
    require(type(known_control_pids) is list and known_control_pids == sorted(set(known_control_pids))
            and all(type(pid) is int and pid > 0 for pid in known_control_pids)
            and set(old['all_known_launcher_pids']) | KNOWN_CONTROLS <= set(known_control_pids), 'complete unique control PID union')
    issued = datetime.datetime.fromisoformat(recorded_utc)
    require(issued.utcoffset() == datetime.timedelta(0), 'canonical UTC ISO issue time required')
    result = copy.deepcopy(old)
    result.update(recorded_utc=recorded_utc, independent_recovery_review=copy.deepcopy(new_peer_ref),
                  fresh_absence=copy.deepcopy(fresh_absence_ref), later_jobs=copy.deepcopy(later_jobs),
                  all_known_launcher_pids=list(known_control_pids))
    require(set(result) == FIELDS and result['direct_tool_terminal_collected'] is False
            and result['parent_exit_reobserved'] is False and result['proof_acceptance'] is False
            and result['full_port_complete'] is False
            and result['admission_scope'] == 'independent_read_only_completed_auditor_only', 'original transport/scope altered')
    return result
