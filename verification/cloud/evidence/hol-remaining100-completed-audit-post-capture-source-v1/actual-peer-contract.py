"""Pure proposed closed actual-peer protocol. Does not issue or authenticate a review."""
import datetime
import re
from pathlib import PurePosixPath

KEYS = '''schema reviewer recorded_utc scope actual_review_passed blocking_findings checked_files
source_contract validator_source_review capture_plan_review capture_result capture_tool_collection
 auditor_tool_collection auditor_report validator_result root_evidence_observation full_report_verified
full106_receipt_anchors_verified complete_tool_output_verified original_transport_gap_preserved
original_tool_terminal_collected original_parent_exit_reobserved new_audit_tool_terminal_collected
new_audit_tool_exit_code compiler_launch_authorized proof_acceptance full_port_complete'''.split()
REF_KEYS = '''source_contract validator_source_review capture_plan_review capture_result capture_tool_collection
 auditor_tool_collection auditor_report validator_result root_evidence_observation'''.split()
SCOPE = 'finite_retained_completed_auditor_report_and_collected_terminal_only'


def require(value,message):
    if not value:raise ValueError(message)


def utc(value):
    require(type(value)is str,'UTC text required')
    value=datetime.datetime.fromisoformat(value)
    require(value.utcoffset()==datetime.timedelta(0),'UTC timestamp required')
    return value


def ref(value):
    require(type(value)is dict and set(value)=={'path','sha256'},'closed peer descriptor')
    p=value['path'];h=value['sha256']
    require(type(p)is str and p.startswith('/') and str(PurePosixPath(p))==p and '..'not in PurePosixPath(p).parts,'canonical peer path')
    require(type(h)is str and re.fullmatch('[0-9a-f]{64}',h)is not None,'peer SHA256 required')


def validate_actual_peer(review,expected_refs,required_checked_files,earliest_utc):
    """Caller must derive these exact pins from authenticated capture/terminal evidence."""
    require(type(review)is dict and set(review)==set(KEYS),'exact27 actual-peer fields')
    require(review['schema']=='hol_completed_audit_independent_actual_terminal_review_v1' and review['scope']==SCOPE,'actual-peer schema/scope')
    require(type(review['reviewer'])is str and review['reviewer'].strip() and review['reviewer']!='root','independent reviewer required')
    require(utc(review['recorded_utc'])>=utc(earliest_utc),'peer review predates actual terminal/capture')
    require(review['blocking_findings']==[],'actual review blockers')
    for name in ('actual_review_passed','full_report_verified','full106_receipt_anchors_verified','complete_tool_output_verified',
                 'original_transport_gap_preserved','new_audit_tool_terminal_collected'):
        require(review[name]is True,'missing actual review fact '+name)
    for name in ('original_tool_terminal_collected','original_parent_exit_reobserved','compiler_launch_authorized','proof_acceptance','full_port_complete'):
        require(review[name]is False,'actual peer exceeds scope '+name)
    require(type(review['new_audit_tool_exit_code'])is int and review['new_audit_tool_exit_code']==0,'new audit terminal must be integer zero')
    require(type(expected_refs)is dict and set(expected_refs)==set(REF_KEYS),'exact expected peer descriptor set')
    for name in REF_KEYS:
        ref(review[name]);ref(expected_refs[name]);require(review[name]==expected_refs[name],'peer descriptor differs '+name)
    require(type(required_checked_files)is dict and bool(required_checked_files),'complete expected peer pin map')
    for p,h in required_checked_files.items():ref({'path':p,'sha256':h})
    require(review['checked_files']==required_checked_files,'peer checked map differs from complete finite closure')
    for value in expected_refs.values():
        require(required_checked_files.get(value['path'])==value['sha256'],'peer omitted descriptor bytes')
    return {'schema':'hol_completed_audit_actual_peer_validation_v1','status':'closed_peer_record_consistency_only',
            'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}


def validate_capture_collection(collection,expected_argv,capture_summary,post_validate_collection):
    """Explicit adapter to the pinned post-V2 complete tool-return parser."""
    require(type(collection)is dict and collection.get('schema')=='hol_completed_audit_post_capture_actual_tool_collection_v1',
            'capture tool collection schema')
    normalized=dict(collection)
    normalized['schema']='hol_remaining100_completed_audit_actual_tool_terminal_collection_v1'
    return post_validate_collection(normalized,expected_argv,capture_summary)
