"""Seal a source-only peer review after exact bounded test and helper evidence."""
import datetime
import hashlib
import json
import stat
import sys
from pathlib import Path

D=Path(__file__).parent
E=D.parent;C=E.parent
LIMIT=16*2**20
pins={}
def encode(value):return (json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def digest(raw):return hashlib.sha256(raw).hexdigest()
def read(path,expected=None):
    before=path.lstat()
    assert stat.S_ISREG(before.st_mode) and before.st_nlink==1 and before.st_size<=LIMIT and path.resolve()==path
    raw=path.read_bytes();after=path.lstat()
    for key in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'):
        assert getattr(before,key)==getattr(after,key)
    actual=digest(raw);assert expected is None or actual==expected
    assert str(path) not in pins or pins[str(path)]==actual
    pins[str(path)]=actual
    return raw
def ref(path):return {'path':str(path),'sha256':pins[str(path)]}
def save(path,value):
    raw=encode(value);assert len(raw)<=LIMIT
    with path.open('xb') as out:out.write(raw)
    return {'path':str(path),'sha256':digest(raw),'bytes':len(raw)}
assert len(sys.argv)==3
helper_manifest_path=Path(sys.argv[1]);helper_manifest_sha=sys.argv[2]
assert helper_manifest_path==D/'helper-compatibility/manifest.json'
main=json.loads(read(D/'source-checks.json','ccbaaa09035c2ececba78d3b057c40cd4f8ae65bc6ec35be2bfaefc1c5691d6d'))
helper=json.loads(read(D/'helper-compatibility/review.json','bbe8f48aa652a65130c2c59bbd92b9a83ac39bfc600d9b0586e79d296cf600d7'))
assert main['total']==98 and main['blocking_findings']==[] and all(x['passed'] is True for x in main['cases'])
assert helper['schema']=='persistent_string_promotion_final_absence_v5_helper_compatibility_review_v1'
assert helper['helper_compatibility_passed'] is True and helper['blocking_findings']==[] and helper['check_count']==251
for report in (main,helper):
    assert report['proof_acceptance'] is False and report['full_port_complete'] is False
    for path,sha in report['checked_files'].items():read(Path(path),sha)
assert main['production_main_or_load_sources_invoked'] is False and main['actual_process_scan_performed'] is False
assert all(helper[k] is False for k in ('proc_access_performed','process_scan_performed','target_sources_executed','load_sources_invoked','physical_identity_or_current_absence_observed','actual_preparation_performed','gate_issued'))
tool=json.loads(read(D/'source-checks-tool-collection.json'))
assert tool['call']['tool_result']['exit_code']==0 and tool['call']['tool_result']['chunk_id']=='c5d30b'
printed=json.loads(tool['call']['tool_result']['output'])
assert printed['report']==ref(D/'source-checks.json') and printed['checks']==98
helper_manifest=json.loads(read(helper_manifest_path,helper_manifest_sha))
assert helper_manifest['checked_source_dependencies']==helper['checked_files']
for path,sha in helper_manifest['checked_files'].items():
    p=Path(path)
    assert p.is_relative_to(D/'helper-compatibility') or str(p) in helper['checked_files']
    read(p,sha)
helper_freeze=json.loads(read(D/'helper-compatibility/freeze.json','815f3dc3ef0423801702378799647195c7dec0f6d458c078f76c8f045438afed'))
assert helper_freeze['manifest']==ref(helper_manifest_path) and helper_freeze['review']==ref(D/'helper-compatibility/review.json')
assert helper_freeze['helper_compatibility_passed'] is True and helper_freeze['blocking_findings']==[]
read(D/'helper-compatibility/freeze-tool-collection.json','a508315fa37a0a8031db33ada3563bd468a898dcbe32f75c7ced3152a2c4a49d')
read(Path(__file__))
source=E/'persistent-string-promotion-final-absence-source-v5/collector.py'
assert pins[str(source)]=='ac781ea80976f633c626eb8e9371ef618e73bf634cb5a9cc926ad2221f6f8ae4'
review={
 'schema':'persistent_string_promotion_final_absence_independent_source_review_v5',
 'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'reviewer':'gen5_history_resume',
 'source_review_passed':True,
 'blocking_findings':[],
 'source':ref(source),
 'details':ref(D/'source-checks.json'),
 'helper_compatibility':ref(D/'helper-compatibility/review.json'),
 'helper_packet_manifest':ref(helper_manifest_path),
 'helper_packet_freeze':ref(D/'helper-compatibility/freeze.json'),
 'checked_files':dict(sorted(pins.items())),
 'checked_files_scope':'Only bounded source and metadata bytes; no prepared payload or process-state observation.',
 'pure_fictional_checks':98,
 'static_helper_checks':251,
 'changed_assignments':main['changed_assignments'],
 'changed_existing_definitions':['validate_prepared'],
 'exact_count_and_session_literal_changes_only':True,
 'other_existing_definitions_byte_identical':True,
 'seven_recovery_utilities_v10_v11_byte_and_ast_identical':True,
 'expected_history_census':{'leaders':467,'controls':42,'positive_sessions':[35992,46479,64642,72360,73700,87689]},
 'genuine_null_job_remains_in_full_prepared_history_not_positive_sessions':True,
 'exact_loader_to_main_source_hash_handoff_verified':True,
 'actual_prepared_history_captured_or_rehashed':False,
 'actual_process_scan_performed':False,
 'actual_prepare_executed':False,
 'actual_gate_issued':False,
 'execution_authorization':False,
 'compiler_launch_authorized':False,
 'proof_acceptance':False,
 'full_port_complete':False,
}
c_ref=save(C/'persistent-string-promotion-final-absence-independent-source-review-v5.json',review)
owned=['review.py','source-checks.json','source-checks-tool-collection.json','finalize.py']
own_refs={str(D/name):pins[str(D/name)] for name in owned}
own_refs[c_ref['path']]=c_ref['sha256']
m_ref=save(D/'manifest.json',{
 'schema':'persistent_string_promotion_final_absence_independent_source_manifest_v5',
 'checked_files':own_refs,
 'supporting_helper_manifest':ref(helper_manifest_path),
 'source_metadata_checked_files':dict(sorted(pins.items())),
 'owned_files':list(own_refs),
 'owned_file_count':len(own_refs),
 'proof_acceptance':False,
 'full_port_complete':False,
})
f_ref=save(D/'freeze.json',{
 'schema':'persistent_string_promotion_final_absence_independent_source_freeze_v5',
 'manifest':m_ref,
 'independent_source_review':c_ref,
 'checked_source_metadata_count':len(pins),
 'source_review_passed':True,
 'actual_process_scan_performed':False,
 'actual_prepare_executed':False,
 'actual_gate_issued':False,
 'proof_acceptance':False,
 'full_port_complete':False,
})
print(json.dumps({'review':c_ref,'manifest':m_ref,'freeze':f_ref,'checked_source_metadata_count':len(pins),'source_review_passed':True,'actual_process_scan_performed':False,'full_port_complete':False},sort_keys=True))
