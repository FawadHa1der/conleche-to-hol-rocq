"""Proposed exact V7 final-boundary peer record; no actual review is issued.

The eventual operational caller must derive all expected pins, groups and times
from authenticated complete job records and independently reparse absence bytes.
This component cannot establish authenticity from a review's own claims.
"""
import datetime
import re
from pathlib import PurePosixPath

KEYS = set('''schema reviewer recorded_utc scope actual_boundary_review_passed blocking_findings checked_files
root_auditor_disposition historical_baseline post_disposition_history final_root_absence
all_jobs_since_disposition_listed all_command_receipts_listed complete_leader_and_control_union_verified
raw_absence_reparsed failed_generations_preserved_and_unusable compiler_launch_authorized proof_acceptance full_port_complete'''.split())
REF_KEYS = {'root_auditor_disposition', 'historical_baseline', 'post_disposition_history', 'final_root_absence'}
SCOPE = 'complete_post_disposition_serial_boundary_only_not_compiler_or_proof_acceptance'


def need(condition, message):
    if not condition:
        raise ValueError(message)


def utc(value):
    need(type(value) is str, 'UTC timestamp required')
    result = datetime.datetime.fromisoformat(value)
    need(result.utcoffset() == datetime.timedelta(0), 'UTC timestamp required')
    return result


def descriptor(value):
    need(type(value) is dict and set(value) == {'path', 'sha256'}, 'closed boundary descriptor required')
    path = value['path']
    need(type(path) is str and path.startswith('/') and path != '/' and '\x00' not in path
         and '\\' not in path and str(PurePosixPath(path)) == path
         and all(part not in ('', '.', '..') for part in path[1:].split('/')), 'canonical descriptor spelling')
    need(type(value['sha256']) is str and re.fullmatch('[0-9a-f]{64}', value['sha256']) is not None,
         'SHA256 descriptor required')


def check_boundary_review(record, expected_refs, complete_expected_pins, earliest_utc, gate_issued_utc):
    """Record consistency only. Expected values may never be copied from record."""
    need(type(record) is dict and set(record) == KEYS, 'closed V7 boundary peer fields')
    need(record['schema'] == 'persistent_string_promotion_v7_independent_final_boundary_review_v1'
         and record['scope'] == SCOPE, 'independent final-boundary schema/scope')
    need(type(record['reviewer']) is str and record['reviewer'].strip() and record['reviewer'] != 'root',
         'distinct actual reviewer required')
    need(type(record['blocking_findings']) is list and record['blocking_findings'] == [], 'boundary review blockers')
    for key in ['actual_boundary_review_passed', 'all_jobs_since_disposition_listed', 'all_command_receipts_listed',
                'complete_leader_and_control_union_verified', 'raw_absence_reparsed',
                'failed_generations_preserved_and_unusable']:
        need(record[key] is True, 'missing complete boundary review fact: ' + key)
    for key in ['compiler_launch_authorized', 'proof_acceptance', 'full_port_complete']:
        need(record[key] is False, 'boundary review cannot grant authority: ' + key)
    need(utc(earliest_utc) <= utc(record['recorded_utc']) <= utc(gate_issued_utc),
         'boundary review must follow complete absence and precede root gate')
    need(type(expected_refs) is dict and set(expected_refs) == REF_KEYS, 'independently derived exact boundary references')
    need(type(complete_expected_pins) is dict and bool(complete_expected_pins), 'derived complete boundary pin map required')
    for path, digest in complete_expected_pins.items():
        descriptor({'path': path, 'sha256': digest})
    need(type(record['checked_files']) is dict and record['checked_files'] == complete_expected_pins,
         'exact complete boundary checked map differs')
    for key in REF_KEYS:
        descriptor(expected_refs[key])
        descriptor(record[key])
        need(record[key] == expected_refs[key], 'boundary descriptor differs: ' + key)
        need(complete_expected_pins.get(expected_refs[key]['path']) == expected_refs[key]['sha256'],
             'expected boundary map omits descriptor: ' + key)
    need(len({ref['path'] for ref in expected_refs.values()}) == len(expected_refs), 'boundary evidence paths aliased')
    return {'schema': 'persistent_string_promotion_v7_boundary_record_shape_result_v1',
            'status': 'supplied_record_consistent_actual_provenance_not_established_here',
            'compiler_launch_authorized': False, 'proof_acceptance': False, 'full_port_complete': False}
