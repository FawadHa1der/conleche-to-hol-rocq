"""Unfrozen V7 recovery-lane source preparation; never a dispatchable gate.

Only the closed disposition shape and conservative chronology route are complete.
Final retained-capture/actual-peer interfaces are deliberately unresolved. No
source test can turn this module into operational scheduling authorization.
"""
import datetime
import json
from pathlib import PurePosixPath
import re

DESIGN_ROOT_SHA256 = 'f349f89b31d5a6ea0a39be4d418c9b00c1cd560e1ba2e57f382301a6ac37b426'
POST_VALIDATOR_SHA256 = '35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3'
POST_ROOT_REVIEW_SHA256 = '22e3ae90a22bad39fed519ddbbd9cb74e9ed4be1fb0c7ddc5a17ba97c53cea37'
POST_PEER_REVIEW_SHA256 = '53aa6778bbb96fa715dc091e569c0fd9a86efbd40fb7fd583ba8397613713d70'
DISPOSITION_KEYS = set('''schema issuer recorded_utc status scope source_contract validator validator_result
root_evidence_observation independent_actual_review tool_collection outer_outcome concrete_bindings
root_activation linux_job_receipt auditor_admission auditor_report recovery_certificate
post_terminal_absence all_jobs_since_audit_listed later_jobs original_transport_gap_preserved
original_tool_terminal_collected original_parent_exit_reobserved new_audit_tool_terminal_collected
new_audit_tool_exit_code compiler_launch_authorized proof_acceptance full_port_complete'''.split())
DESCRIPTOR_KEYS = set('''source_contract validator validator_result root_evidence_observation
independent_actual_review tool_collection outer_outcome concrete_bindings root_activation
linux_job_receipt auditor_admission auditor_report recovery_certificate post_terminal_absence'''.split())

# These are SOURCE contracts, not actual run anchors. Final source pins must be
# reviewed before replacing any null. The eventual concrete run anchors belong
# only to a separately issued root one-shot gate; no such gate exists here.
UNRESOLVED_SOURCE_INTERFACES = {
    'retained_capture_bundle_contract': None,
    'capture_source_root_review': None,
    'exact_actual_peer_validator': None,
    'actual_peer_source_root_review': None,
    'root_disposition_source_contract_descriptor': None,
    'independent_complete_final_boundary_contract': None,
}


def need(condition, message):
    if not condition:
        raise ValueError(message)


def exact(value, fields, label):
    need(type(value) is dict and set(value) == fields, label + ': exact fields required')


def timestamp(value):
    need(type(value) is str, 'UTC timestamp string required')
    try:
        stamp = datetime.datetime.fromisoformat(value)
    except ValueError as error:
        raise ValueError('invalid UTC timestamp') from error
    need(stamp.utcoffset() == datetime.timedelta(0), 'UTC required')
    return stamp


def descriptor(value):
    exact(value, {'path', 'sha256'}, 'descriptor')
    path, digest = value['path'], value['sha256']
    need(type(path) is str and path.startswith('/') and path != '/' and '\x00' not in path
         and '\\' not in path and str(PurePosixPath(path)) == path
         and all(part not in ('', '.', '..') for part in path[1:].split('/')),
         'canonical absolute lexical descriptor required')
    need(type(digest) is str and re.fullmatch('[0-9a-f]{64}', digest) is not None, 'exact SHA256 required')


def strict_document(raw):
    need(type(raw) is bytes and len(raw) <= 1024 * 1024, 'bounded primitive disposition bytes required')
    def pairs(rows):
        result = {}
        for key, value in rows:
            need(key not in result, 'duplicate JSON key')
            result[key] = value
        return result
    def reject(value):
        raise ValueError('float/nonfinite JSON forbidden')
    text = raw.decode('utf-8', 'strict')
    need(not text.startswith('\ufeff'), 'BOM forbidden')
    return json.loads(text, object_pairs_hook=pairs, parse_float=reject, parse_constant=reject)


def check_root_disposition_shape(raw):
    """Necessary shape checks only, with no byte/provenance authentication claim."""
    value = strict_document(raw)
    exact(value, DISPOSITION_KEYS, 'root disposition')
    need(value['schema'] == 'hol_remaining100_completed_audit_root_terminal_disposition_v1'
         and value['issuer'] == 'root', 'exact root disposition schema')
    need(value['status'] == 'read_only_completed_auditor_report_verified'
         and value['scope'] == 'completed_remaining100_auditor_collection_only_not_compiler_admission',
         'read-only auditor disposition scope')
    timestamp(value['recorded_utc'])
    for key in DESCRIPTOR_KEYS:
        descriptor(value[key])
    need(len({value[key]['path'] for key in DESCRIPTOR_KEYS}) == len(DESCRIPTOR_KEYS),
         'distinct disposition authority/evidence paths required')
    need(value['original_transport_gap_preserved'] is True and value['original_tool_terminal_collected'] is False
         and value['original_parent_exit_reobserved'] is False, 'old 42729 gap cannot be repaired')
    need(value['new_audit_tool_terminal_collected'] is True
         and type(value['new_audit_tool_exit_code']) is int and value['new_audit_tool_exit_code'] == 0,
         'only the new completed audit has a collected zero terminal')
    for key in ['compiler_launch_authorized', 'proof_acceptance', 'full_port_complete']:
        need(value[key] is False, 'read-only disposition cannot authorize or accept: ' + key)
    # Root's explicit initial-route restriction preserves accepted model order:
    # no job between successful audit and its independent/root disposition.
    # Any V7 jobs are separate and must start after this disposition.
    need(value['all_jobs_since_audit_listed'] is True and type(value['later_jobs']) is list
         and value['later_jobs'] == [], 'initial V7 route requires no disposition-time later jobs')
    return value


def require_final_source_interfaces():
    need(all(type(value) is dict and set(value) == {'path', 'sha256'}
             for value in UNRESOLVED_SOURCE_INTERFACES.values()),
         'V7 operational source interfaces remain unresolved; no dispatch')
    for value in UNRESOLVED_SOURCE_INTERFACES.values():
        descriptor(value)


def validate_operational_recovery_gate(*args, **kwargs):
    # Deliberately no callbacks, reads, imports, scans, writes or dispatch here.
    # The final operation must revalidate exact captured bytes with the reviewed
    # V2 validator, compare its entire actual result, authenticate the distinct
    # actual peer/capture contracts, and replay the preserved V6 historical and
    # recipe predicates before resource/provenance/final absence sequencing.
    require_final_source_interfaces()
    raise ValueError('V7 dispatch is not implemented until final interfaces are reviewed')
