"""Synthetic design checks only. No actual gate, process, receipt or artifact IO."""
import copy
import hashlib
import json
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
MODEL = HERE / 'transition_model.py'
model_bytes = MODEL.read_bytes()
namespace = {'__name__': 'synthetic_transition_model'}
exec(compile(model_bytes, str(MODEL), 'exec'), namespace)
validate = namespace['validate_transition']

def ref(name):
    return {'path': '/synthetic-only/' + name, 'sha256': hashlib.sha256(name.encode()).hexdigest()}

def leader(pid):
    return dict(pid=pid, pgrp=pid, ppid=1, starttime=pid * 10)

def stamp(n):
    return '2040-01-01T00:%02d:%02d+00:00' % divmod(n, 60)

def job(sid, pid, start, role='later_proof', fail=False):
    return dict(session_id=sid, role=role, collection_complete=True, collection_method='write_stdin',
                collected_exit=int(fail), outcome_exit=int(fail), output_matches_outcome=True,
                command_count=1, receipt_refs=[ref('receipt-%d' % sid)], leaders=[leader(pid)],
                launcher_pids=[pid + 10000], started_utc=stamp(start), finished_utc=stamp(start + 1),
                collected_utc=stamp(start + 2), preservation=None,
                proof_acceptance=False, full_port_complete=False)

def fixture():
    rows = [dict(ref('recovered-%03d' % i), leader=leader(2000 + i),
                 command=['synthetic-only'], exit_code=0, status='ok', label=str(i),
                 started_utc=stamp(1), finished_utc=stamp(2)) for i in range(106)]
    authority = dict(auditor_recipe=ref('fictional-bound-auditor'), recovery_certificate=ref('recovery'),
                     recovery_admission_scope='independent_read_only_completed_auditor_only',
                     recovered_receipts=rows, known_eight=copy.deepcopy(rows[:8]),
                     baseline_leaders=[leader(1000+i) for i in range(124)],
                     all_known_launcher_pids=[3001, 3002], recovery_recorded_utc=stamp(10),
                     producer_result_sha256=ref('result')['sha256'], producer_ledger_sha256=ref('ledger')['sha256'])
    audit = job(50000, 4000, 20, 'independent_read_only_completed_HOL_auditor')
    verify = dict(recipe=copy.deepcopy(authority['auditor_recipe']), report=ref('full-audit-report'),
                  independent_review=ref('independent-review'), root_disposition=ref('root-disposition'),
                  report_status='actual_remaining100_exact516_exports_and_strict_chain_verified',
                  new_command_count=106, exact_closed_exports=516, prospective_math_prefix_replayed=342,
                  producer_result_sha256=authority['producer_result_sha256'],
                  producer_ledger_sha256=authority['producer_ledger_sha256'],
                  all_new_receipt_hashes=[row['sha256'] for row in rows], full_snapshot_finished=True,
                  independent_verified=True, root_scope_accepted=True, transport_gap_preserved=True,
                  verified_utc=stamp(25), historical_registry446_or_stage2_acceptance=False,
                  port_proof_acceptance=False, full_port_complete=False)
    boundary = dict(schema='persistent_string_promotion_post_recovery_serial_boundary_v1', issuer='root',
                    recovery_certificate=copy.deepcopy(authority['recovery_certificate']),
                    direct_tool_terminal_collected=False, parent_exit_reobserved=False,
                    recovered_receipts=copy.deepcopy(rows), auditor_job=audit, audit_verification=verify,
                    later_jobs=[], all_jobs_since_recovery_listed=True, all_command_receipts_listed=True,
                    all_leaders=[], all_known_launcher_pids=[], fresh_absence={}, recorded_utc=stamp(100),
                    compilation_authorized=False, proof_acceptance=False, full_port_complete=False)
    rebuild(authority, boundary)
    return authority, boundary

def rebuild(authority, boundary):
    jobs = [boundary['auditor_job']] + boundary['later_jobs']
    groups = [authority['baseline_leaders'], [r['leader'] for r in boundary['recovered_receipts']]]
    groups += [j['leaders'] for j in jobs]
    boundary['all_leaders'] = namespace['union'](groups)
    pids = set(authority['all_known_launcher_pids'])
    for j in jobs:
        pids.update(j['launcher_pids'])
    boundary['all_known_launcher_pids'] = sorted(pids)
    boundary['fresh_absence'] = dict(started_utc=stamp(90), finished_utc=stamp(91),
        leaders=copy.deepcopy(boundary['all_leaders']), required_absent_pids=sorted(pids),
        observed_pids=[1, 7], raw_stat_reparsed=True, members=[], errors=[], disappeared=[],
        proof_acceptance=False, full_port_complete=False)

def setpath(obj, path, value):
    for key in path[:-1]:
        obj = obj[key]
    obj[path[-1]] = value

checks = []
def positive(name, mutate=lambda a,b: None):
    a,b = fixture(); mutate(a,b); result = validate(a,b)
    assert result['status'] == 'transition_consistent_not_authorized'
    assert all(result[k] is False for k in ('compilation_authorized','proof_acceptance','full_port_complete'))
    checks.append(dict(name=name, expected='consistent_not_authorized', passed=True, group_count=result['recorded_group_count']))

def negative(name, mutate, setup=lambda a,b: None):
    a,b = fixture(); setup(a,b); mutate(a,b)
    try:
        validate(a,b)
    except (ValueError, KeyError, TypeError, AttributeError):
        checks.append(dict(name=name, expected='refused', passed=True)); return
    raise AssertionError('accepted negative fixture: '+name)

def with_success(a,b):
    b['later_jobs']=[job(50001, 4001, 30)]; rebuild(a,b)

def with_failure_preserved(a,b):
    failed=job(50001,4001,30,fail=True)
    failed['preservation']=dict(record=ref('whole-generation-preserved'),whole_generation_preserved=True,
        independently_verified=True, usable_as_origin=False,verified_utc=stamp(50),preserved_by_sessions=[50002])
    b['later_jobs']=[failed,job(50002,4002,40,'whole_failed_generation_preservation')]
    rebuild(a,b)

positive('collected_auditor_plus_fresh_231_groups')
positive('later_success_adds_receipt_and_control_pid',with_success)
positive('later_failed_generation_preserved_by_separate_collected_job',with_failure_preserved)

negative('future_auditor_recipe_null',lambda a,b: a.update(auditor_recipe=None))
negative('recovery_scope_cannot_compile',lambda a,b: a.update(recovery_admission_scope='compile'))
for key in ('direct_tool_terminal_collected','parent_exit_reobserved','compilation_authorized','proof_acceptance','full_port_complete'):
    negative(key+'_cannot_be_true',lambda a,b,key=key: b.update({key:True}))
negative('wrong_recovery_hash',lambda a,b: b['recovery_certificate'].update(sha256='0'*64))
negative('reordered_recovered_receipts',lambda a,b: b['recovered_receipts'].reverse())
negative('omitted_recovered_receipt',lambda a,b: b['recovered_receipts'].pop())
negative('substituted_recovered_command',lambda a,b: b['recovered_receipts'][0].update(command=['different']))
negative('omitted_known_eight_member',lambda a,b: a['known_eight'].append(dict(ref('omitted'),leader=leader(2999))))
negative('historical_baseline_not124',lambda a,b: a['baseline_leaders'].pop())
for key in ('all_jobs_since_recovery_listed','all_command_receipts_listed'):
    negative(key+'_must_be_true',lambda a,b,key=key: b.update({key:False}))
audit_mutations={
 'lost42729_cannot_be_ordinary':('session_id',42729),
 'uncollected_auditor':('collection_complete',False),
 'recovered_terminal_not_ordinary':('collection_method','persisted_outcome'),
 'output_outcome_mismatch':('output_matches_outcome',False),
 'failed_auditor':('collected_exit',1),
 'exit_type_coercion':('collected_exit',False),
 'zero_command_auditor':('command_count',0),
 'boolean_command_count':('command_count',True),
 'wrong_auditor_role':('role','compile'),
 'audit_started_before_recovery':('started_utc',stamp(9)),
 'audit_collected_before_finish':('collected_utc',stamp(20)),
 'unknown_control_pids':('launcher_pids',[]),
 'ordinary_unknown_field':('extra','forbidden')}
for name,(key,value) in audit_mutations.items():
    negative(name,lambda a,b,key=key,value=value: b['auditor_job'].update({key:value}))
verify_mutations={
 'missing_full_report':('report',None),'missing_independent_review':('independent_review',None),
 'missing_root_disposition':('root_disposition',None),'summary_not_full_status':('report_status','summary'),
 'wrong_106_count':('new_command_count',105),'wrong516_exports':('exact_closed_exports',515),
 'wrong342_prefix':('prospective_math_prefix_replayed',341),'wrong_producer_result':('producer_result_sha256','0'*64),
 'wrong_producer_ledger':('producer_ledger_sha256','0'*64),'snapshot_not_finished':('full_snapshot_finished',False),
 'not_independently_verified':('independent_verified',False),'root_not_accepted':('root_scope_accepted',False),
 'transport_gap_erased':('transport_gap_preserved',False),'old_registry_acceptance':('historical_registry446_or_stage2_acceptance',True),
 'audit_port_acceptance':('port_proof_acceptance',True),'audit_full_port':('full_port_complete',True),
 'audit_verification_predates_collection':('verified_utc',stamp(21))}
for name,(key,value) in verify_mutations.items():
    negative(name,lambda a,b,key=key,value=value: b['audit_verification'].update({key:value}))
negative('audited_receipt_order_changed',lambda a,b:b['audit_verification']['all_new_receipt_hashes'].reverse())
negative('audited_recipe_changed',lambda a,b:b['audit_verification'].update(recipe=ref('other-recipe')))
negative('later_group_omitted',lambda a,b:b['all_leaders'].pop(),with_success)
negative('later_control_pid_omitted',lambda a,b:b['all_known_launcher_pids'].pop(),with_success)
negative('duplicate_new_session',lambda a,b:b['later_jobs'][0].update(session_id=50000),with_success)
negative('duplicate_new_receipt',lambda a,b:b['later_jobs'][0].update(receipt_refs=copy.deepcopy(b['auditor_job']['receipt_refs'])),with_success)
negative('overlapping_new_jobs',lambda a,b:b['later_jobs'][0].update(started_utc=stamp(21)),with_success)
negative('failed_generation_unpreserved',lambda a,b:b['later_jobs'][0].update(preservation=None),with_failure_preserved)
for key,value in [('whole_generation_preserved',False),('independently_verified',False),('usable_as_origin',True),
                  ('verified_utc',stamp(31)),('preserved_by_sessions',[]),('preserved_by_sessions',[59999])]:
    negative('preservation_'+key+'_'+str(value),lambda a,b,key=key,value=value:b['later_jobs'][0]['preservation'].update({key:value}),with_failure_preserved)
negative('preservation_job_wrong_role',lambda a,b:b['later_jobs'][1].update(role='different'),with_failure_preserved)
negative('preservation_not_yet_verified_at_absence',lambda a,b:b['later_jobs'][0]['preservation'].update(verified_utc=stamp(95)),with_failure_preserved)
absence_mutations={
 'stale_absence':('started_utc',stamp(21)), 'empty_scan':('observed_pids',[]),
 'unparsed_raw_scan':('raw_stat_reparsed',False),'live_group_members':('members',[1]),
 'process_scan_errors':('errors',['EACCES']),'disappeared_process':('disappeared',[7]),
 'prior_launcher_still_present':('observed_pids',[1,3001]),'prior_leader_still_present':('observed_pids',[1,2000]),
 'absence_proof_acceptance':('proof_acceptance',True),'absence_full_port':('full_port_complete',True)}
for name,(key,value) in absence_mutations.items():
    negative(name,lambda a,b,key=key,value=value:b['fresh_absence'].update({key:value}))
negative('fresh_absence_leader_omission',lambda a,b:b['fresh_absence']['leaders'].pop())
negative('fresh_absence_pid_omission',lambda a,b:b['fresh_absence']['required_absent_pids'].pop())
negative('root_unknown_field',lambda a,b:b.update(extra='forbidden'))
negative('root_not_root',lambda a,b:b.update(issuer='synthetic-peer'))
negative('timezone_not_utc',lambda a,b:b.update(recorded_utc='2040-01-01T00:01:40+01:00'))

assert MODEL.read_bytes() == model_bytes
result=dict(schema='persistent_string_promotion_recovery_transition_design_tests_v1',
            status='synthetic_design_checks_passed', synthetic_only=True, actual_bindings=None,
            model_sha256=hashlib.sha256(model_bytes).hexdigest(), positives=sum(c['expected']!='refused' for c in checks),
            negatives=sum(c['expected']=='refused' for c in checks), checks=checks,
            actual_gate_created=False, actual_job_started=False, operational_readiness=False,
            compilation_authorized=False, proof_acceptance=False, full_port_complete=False)
print(json.dumps(result,sort_keys=True,indent=2))
