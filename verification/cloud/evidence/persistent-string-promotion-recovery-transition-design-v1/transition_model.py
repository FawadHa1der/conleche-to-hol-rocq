"""Pure design model for a post-recovery serial boundary, not a launcher.

Inputs are already authenticated, supplied metadata. This model does not read
or authenticate any byte source, process, file alias or kernel result. Actual
implementation must retain the reviewed V6 strict byte/JSON/path/process checks.
It never returns compilation or proof authorization.
"""
import datetime

def require(value, message):
    if not value:
        raise ValueError(message)

def same(a, b):
    if type(a) is not type(b):
        return False
    if type(a) is dict:
        return a.keys() == b.keys() and all(same(a[k], b[k]) for k in a)
    if type(a) is list:
        return len(a) == len(b) and all(same(x, y) for x, y in zip(a, b))
    return a == b

def fields(value, names):
    require(type(value) is dict and set(value) == set(names.split()), 'closed fields')

def number(value, minimum=0):
    require(type(value) is int and value >= minimum, 'integer required')

def instant(value):
    require(type(value) is str, 'timestamp text')
    result = datetime.datetime.fromisoformat(value)
    require(result.utcoffset() == datetime.timedelta(0), 'UTC required')
    return result

def no_acceptance(value):
    require(value['proof_acceptance'] is False and value['full_port_complete'] is False, 'acceptance flag')

def descriptor(value):
    fields(value, 'path sha256')
    require(type(value['path']) is str and value['path'].startswith('/'), 'absolute descriptor')
    require(type(value['sha256']) is str and len(value['sha256']) == 64 and
            all(c in '0123456789abcdef' for c in value['sha256']), 'SHA256 descriptor')

def union(groups):
    result = {}
    for group in groups:
        require(type(group) is list, 'leader list')
        for leader in group:
            fields(leader, 'pid pgrp ppid starttime')
            for value in leader.values():
                number(value, 1)
            require(leader['pgrp'] == leader['pid'], 'group leader mismatch')
            require(leader['pid'] not in result, 'duplicate leader identity')
            result[leader['pid']] = leader
    return [result[k] for k in sorted(result)]

def ordinary_job(job, after, seen, receipt_paths):
    """Model only the new *collected* jobs; never applies to lost42729."""
    fields(job, 'session_id role collection_complete collection_method collected_exit '
           'outcome_exit output_matches_outcome command_count receipt_refs leaders '
           'launcher_pids started_utc finished_utc collected_utc preservation proof_acceptance full_port_complete')
    number(job['session_id'], 1)
    require(job['session_id'] not in seen and job['session_id'] not in (2664, 42729), 'old/duplicate session')
    seen.add(job['session_id'])
    require(job['collection_complete'] is True and job['collection_method'] == 'write_stdin' and
            job['output_matches_outcome'] is True, 'explicit exact new tool terminal required')
    number(job['collected_exit'])
    number(job['outcome_exit'])
    require(job['collected_exit'] in (0, 1) and job['collected_exit'] == job['outcome_exit'], 'terminal mismatch')
    require(after <= instant(job['started_utc']) <= instant(job['finished_utc']) <= instant(job['collected_utc']), 'job chronology')
    number(job['command_count'], 1)
    require(type(job['receipt_refs']) is list and job['command_count'] == len(job['receipt_refs']) == len(job['leaders']), 'complete recorded commands required')
    for ref in job['receipt_refs']:
        descriptor(ref)
        require(ref['path'] not in receipt_paths, 'duplicate receipt path')
        receipt_paths.add(ref['path'])
    union([job['leaders']])
    require(type(job['launcher_pids']) is list and len(job['launcher_pids']) > 0, 'all known control PIDs required')
    for pid in job['launcher_pids']:
        number(pid, 1)
    if job['collected_exit']:
        preserve = job['preservation']
        fields(preserve, 'record whole_generation_preserved independently_verified usable_as_origin verified_utc preserved_by_sessions')
        descriptor(preserve['record'])
        require(preserve['whole_generation_preserved'] is True and preserve['independently_verified'] is True and
                preserve['usable_as_origin'] is False, 'failed generation preservation required')
        require(instant(preserve['verified_utc']) >= instant(job['collected_utc']), 'preservation predates collection')
        require(type(preserve['preserved_by_sessions']) is list and len(preserve['preserved_by_sessions']) > 0,
                'preservation actual collected sessions required')
        for sid in preserve['preserved_by_sessions']:
            number(sid, 1)
        require(len(set(preserve['preserved_by_sessions'])) == len(preserve['preserved_by_sessions']),
                'duplicate preservation sessions')
    else:
        require(job['preservation'] is None, 'successful job unexpected failed-generation disposition')
    no_acceptance(job)
    return instant(job['collected_utc'])

def validate_transition(authority, boundary):
    """Consistency of a fictional materialized boundary; no authority is issued."""
    fields(boundary, 'schema issuer recovery_certificate direct_tool_terminal_collected parent_exit_reobserved '
           'recovered_receipts auditor_job audit_verification later_jobs all_jobs_since_recovery_listed '
           'all_command_receipts_listed all_leaders all_known_launcher_pids fresh_absence recorded_utc '
           'compilation_authorized proof_acceptance full_port_complete')
    require(boundary['schema'] == 'persistent_string_promotion_post_recovery_serial_boundary_v1' and
            boundary['issuer'] == 'root', 'root transition schema')
    require(authority['auditor_recipe'] is not None, 'actual audited successor is still unbound')
    descriptor(authority['auditor_recipe'])
    require(same(boundary['recovery_certificate'], authority['recovery_certificate']), 'immutable recovery anchor')
    require(authority['recovery_admission_scope'] == 'independent_read_only_completed_auditor_only', 'recovery scope widened')
    require(boundary['direct_tool_terminal_collected'] is False and boundary['parent_exit_reobserved'] is False, 'lost collection must remain explicit')
    require(type(boundary['recovered_receipts']) is list and len(boundary['recovered_receipts']) == 106 and
            same(boundary['recovered_receipts'], authority['recovered_receipts']), 'exact all106 recovered command metadata required')
    require(all(row in boundary['recovered_receipts'] for row in authority['known_eight']), 'known eight cannot be omitted')
    require(len(authority['baseline_leaders']) == 124, 'exact historical baseline size')
    recovered_leaders = [row['leader'] for row in boundary['recovered_receipts']]
    groups = [authority['baseline_leaders'], recovered_leaders]
    require(len(union(groups)) == 230, 'baseline plus recovered leader union')
    require(boundary['all_jobs_since_recovery_listed'] is True and boundary['all_command_receipts_listed'] is True, 'root complete history assertion required')
    receipt_paths = {row['path'] for row in boundary['recovered_receipts']}
    require(len(receipt_paths) == 106, 'recovered receipt paths not unique')
    seen = set()
    audit = boundary['auditor_job']
    last = ordinary_job(audit, instant(authority['recovery_recorded_utc']), seen, receipt_paths)
    require(audit['role'] == 'independent_read_only_completed_HOL_auditor' and
            audit['collected_exit'] == 0 and audit['command_count'] == 1, 'one successful actually collected completed-auditor job required')
    groups.append(audit['leaders'])
    pids = set(authority['all_known_launcher_pids']) | set(audit['launcher_pids'])
    verify = boundary['audit_verification']
    fields(verify, 'recipe report independent_review root_disposition report_status new_command_count '
           'exact_closed_exports prospective_math_prefix_replayed producer_result_sha256 producer_ledger_sha256 '
           'all_new_receipt_hashes full_snapshot_finished independent_verified root_scope_accepted '
           'transport_gap_preserved verified_utc historical_registry446_or_stage2_acceptance port_proof_acceptance full_port_complete')
    require(same(verify['recipe'], authority['auditor_recipe']), 'completed auditor recipe differs')
    for key in ('report', 'independent_review', 'root_disposition'):
        descriptor(verify[key])
    require(verify['report_status'] == 'actual_remaining100_exact516_exports_and_strict_chain_verified', 'full auditor report required')
    for key, expected in [('new_command_count', 106), ('exact_closed_exports', 516), ('prospective_math_prefix_replayed', 342)]:
        require(type(verify[key]) is int and verify[key] == expected, 'auditor coverage changed')
    require(verify['producer_result_sha256'] == authority['producer_result_sha256'] and
            verify['producer_ledger_sha256'] == authority['producer_ledger_sha256'], 'audited generation changed')
    require(same(verify['all_new_receipt_hashes'], [row['sha256'] for row in authority['recovered_receipts']]), 'audited command set/order changed')
    require(verify['full_snapshot_finished'] is True and verify['independent_verified'] is True and
            verify['root_scope_accepted'] is True and verify['transport_gap_preserved'] is True, 'auditor independent/root disposition incomplete')
    require(verify['historical_registry446_or_stage2_acceptance'] is False and
            verify['port_proof_acceptance'] is False and verify['full_port_complete'] is False, 'audit scope widened')
    require(instant(verify['verified_utc']) >= last, 'audit verification predates collection')
    last = instant(verify['verified_utc'])
    require(type(boundary['later_jobs']) is list, 'later job vector')
    for job in boundary['later_jobs']:
        last = ordinary_job(job, last, seen, receipt_paths)
        groups.append(job['leaders'])
        pids.update(job['launcher_pids'])
    indexed_jobs = {job['session_id']: job for job in boundary['later_jobs']}
    for job in boundary['later_jobs']:
        preserve = job['preservation']
        if preserve is None:
            continue
        for sid in preserve['preserved_by_sessions']:
            require(sid in indexed_jobs, 'unlisted preservation session')
            archive = indexed_jobs[sid]
            require(archive['role'] == 'whole_failed_generation_preservation' and archive['collected_exit'] == 0,
                    'preservation session unsuccessful or wrong role')
            require(instant(job['collected_utc']) <= instant(archive['started_utc']) <=
                    instant(archive['collected_utc']) <= instant(preserve['verified_utc']), 'preservation chain chronology')
        last = max(last, instant(preserve['verified_utc']))
    expected_leaders = union(groups)
    require(same(boundary['all_leaders'], expected_leaders), 'complete leader union changed')
    require(same(boundary['all_known_launcher_pids'], sorted(pids)), 'known launcher PID union changed')
    absence = boundary['fresh_absence']
    fields(absence, 'started_utc finished_utc leaders required_absent_pids observed_pids raw_stat_reparsed '
           'members errors disappeared proof_acceptance full_port_complete')
    require(same(absence['leaders'], expected_leaders) and same(absence['required_absent_pids'], sorted(pids)), 'fresh absence union differs')
    require(type(absence['observed_pids']) is list and len(absence['observed_pids']) > 0, 'nonempty fresh scan')
    for pid in absence['observed_pids']:
        number(pid, 1)
    require(not (set(absence['observed_pids']) & (pids | {r['pid'] for r in expected_leaders})), 'prior process remains')
    require(absence['raw_stat_reparsed'] is True and absence['members'] == [] and
            absence['errors'] == [] and absence['disappeared'] == [], 'strict absence required')
    require(last <= instant(absence['started_utc']) <= instant(absence['finished_utc']) <= instant(boundary['recorded_utc']), 'fresh absence predates completion')
    no_acceptance(absence)
    require(boundary['compilation_authorized'] is False, 'boundary cannot issue compilation permission')
    no_acceptance(boundary)
    return dict(status='transition_consistent_not_authorized', recorded_group_count=len(expected_leaders),
                new_collected_sessions=sorted(seen), compilation_authorized=False,
                proof_acceptance=False, full_port_complete=False)
