"""Seal the independent finalized absence-launch source review; no runtime."""
import datetime,hashlib,json,stat
from pathlib import Path
D=Path(__file__).parent;E=D.parent;C=E.parent;O=E/'persistent-string-promotion-final-absence-root-launch-v6'
LIMIT=16*2**20;pins={}
def encode(v):return(json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def read(p,h=None):
 before=p.lstat();assert p.is_relative_to(C)and stat.S_ISREG(before.st_mode)and before.st_nlink==1 and before.st_size<=LIMIT and p.resolve()==p
 raw=p.read_bytes();after=p.lstat()
 for k in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'):assert getattr(before,k)==getattr(after,k)
 actual=hashlib.sha256(raw).hexdigest();assert h is None or actual==h
 assert str(p)not in pins or pins[str(p)]==actual;pins[str(p)]=actual;return raw
def doc(p,h=None):return json.loads(read(p,h))
def ref(p):return {'path':str(p),'sha256':pins[str(p)]}
def save(p,value):
 raw=encode(value);assert len(raw)<=LIMIT
 with p.open('xb')as out:out.write(raw)
 return {'path':str(p),'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw)}
main=doc(D/'metadata-source-checks.json','99ec39ef6e15b67037e89e0fda4af874cab0c7ff41d92ce5934f8db6477040bd')
H=D/'helper-conservation'
helper=doc(H/'review.json','51321c48d7ebb8a6d397a7de8388830ccc9a88aec5d302a1a413399b4b14ec94')
assert main['source_review_passed']is True and main['blocking_findings']==[] and main['check_count']==60 and all(x['passed']is True for x in main['checks'])
assert helper['helper_conservation_review_passed']is True and helper['blocking_findings']==[] and helper['check_count']==202 and helper['helper_definition_count']==6
for record in (main,helper):
 for name,digest in record['checked_files'].items():read(Path(name),digest)
 for flag in ('proof_acceptance','full_port_complete','execution_authorization'):assert record[flag]is False
assert main['target_top_level_modules_imported']is False and main['issuer_or_confirmer_executed']is False and main['activation_or_scan_performed']is False
assert all(helper[k]is False for k in ('target_top_level_imports_executed','generator_executed','collector_executed','issuer_executed','confirmer_executed','actual_scan_performed','actual_activation_issued'))
manifest=doc(H/'manifest.json','6853a6518cd97f38db9956d97776bcc942c7012bb965a73678640831e7a1188d')
assert manifest['checked_source_and_control_inputs']==helper['checked_files']
for name,digest in manifest['checked_files'].items():read(Path(name),digest)
hf=doc(H/'freeze.json','180dfd1cca012ae4a7431d5da81bd0b5217a67df9a90aa19b15fd4c23aa6cf35')
assert hf['manifest']==ref(H/'manifest.json') and hf['review']==ref(H/'review.json') and hf['helper_conservation_review_passed']is True and hf['blocking_findings']==[]
read(H/'freeze-tool-collection.json','e6c16c3951d77066d4f1987cf1525ae2cbbcc24275a79d50c81eefe67aab1b95')
calls=doc(D/'metadata-review-tool-collection.json');call=calls['call']
assert call['tool_result']['chunk_id']=='858326'and call['tool_result']['exit_code']==0
assert json.loads(call['tool_result']['output'])['report']==ref(D/'metadata-source-checks.json')
read(D/'terminator-probe-tool-collection.json')
read(Path(__file__))
record={
 'schema':'persistent_string_promotion_final_absence_launch_independent_source_review_v6',
 'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'reviewer':'gen5_history_resume','source_review_passed':True,'blocking_findings':[],
 'issue_source':ref(O/'issue-request.py'),'confirm_source':ref(O/'confirm-scan.py'),
 'source_manifest':ref(O/'source-manifest.json'),'source_freeze':ref(O/'source-freeze.json'),
 'details':ref(D/'metadata-source-checks.json'),'helper_conservation':ref(H/'review.json'),
 'supporting_manifest':ref(H/'manifest.json'),'supporting_freeze':ref(H/'freeze.json'),
 'actual_preparation_acceptance':main['accepted_preparation'],
 'prepared_result':main['prepared_result'],'post_disposition_history':main['actual_prepared_history'],
 'current_source_applicability':main['current_applicability'],
 'checked_files':dict(sorted(pins.items())),
 'checked_files_scope':'Bounded source and metadata including accepted prepared JSON; no selected input payload contents, current process scan or independent replay of capture passes.',
 'metadata_and_pure_predicate_checks':60,'helper_conservation_checks':202,
 'unchanged_helper_definitions':6,'issuer_literal_substitutions':13,'confirmer_literal_substitutions':9,
 'exact_predecessor_inverse_bytes_and_ast':True,
 'complete_prepared_history_authenticated':True,
 'ordinary_jobs':7,'worker_groups':467,'control_pids':42,'complete_input_refs':7720,
 'positive_sessions':[35992,46479,64642,72360,73700,87689],
 'genuine_null_job_preserved':True,'strict_synchronous_null_session_no_poll_route_unchanged':True,
 'full11_terminal_validator_and_raw_scan_predicates_unchanged':True,
 'scan_age_limit_added':False,
 'selected_pure_validator_definitions_evaluated':True,
 'target_top_level_modules_imported':False,'issuer_or_confirmer_executed':False,
 'actual_activation_issued':False,'actual_process_scan_performed':False,
 'current_process_absence_observed':False,'actual_full_preparation_accepted':False,
 'selected_input_payload_contents_read':False,'gate_issued':False,
 'execution_authorization':False,'compiler_launch_authorized':False,
 'proof_acceptance':False,'full_port_complete':False}
cref=save(C/'persistent-string-promotion-final-absence-launch-independent-source-review-v6.json',record)
names=['review.py','metadata-source-checks.json','metadata-review-tool-collection.json','terminator-probe-tool-collection.json','finalize.py']
owned={str(D/n):pins[str(D/n)]for n in names};owned[cref['path']]=cref['sha256']
mref=save(D/'manifest.json',{'schema':'persistent_string_promotion_final_absence_launch_independent_manifest_v6','checked_files':owned,'source_metadata_checked_files':dict(sorted(pins.items())),'supporting_manifest':ref(H/'manifest.json'),'file_count':len(owned),'source_review_passed':True,'actual_scan_or_activation':False,'proof_acceptance':False,'full_port_complete':False})
fref=save(D/'freeze.json',{'schema':'persistent_string_promotion_final_absence_launch_independent_freeze_v6','manifest':mref,'independent_source_review':cref,'source_review_passed':True,'metadata_checks':60,'helper_checks':202,'checked_source_metadata_count':len(pins),'actual_scan_or_activation':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'review':cref,'manifest':mref,'freeze':fref,'checked_source_metadata_count':len(pins),'source_review_passed':True,'actual_scan_or_activation':False,'full_port_complete':False},sort_keys=True))
