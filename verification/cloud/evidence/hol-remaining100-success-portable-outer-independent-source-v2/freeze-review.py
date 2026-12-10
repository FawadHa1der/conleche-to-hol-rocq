"""Freeze finite V2 source/failure review only; no runtime maps or operational calls."""
import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'hol-remaining100-success-portable-outer-source-v2';P=E/'hol-remaining100-success-portable-outer-independent-source-v2'
REPORT=C/'hol-remaining100-success-portable-outer-independent-source-review-v2.json'
def raw(p,d=None):
 b=Path(p).read_bytes();assert len(b)<8*2**20
 if d is not None:assert hashlib.sha256(b).hexdigest()==d,str(p)
 return b
def ref(p):return {'path':str(p),'sha256':hashlib.sha256(raw(p)).hexdigest()}
def save(p,v):
 with p.open('x') as f:json.dump(v,f,sort_keys=True,indent=2);f.write('\n')
controls={str(H/'manifest.json'):'b6ec2f38443710c5bafb114f2e3b62522c409cbbd349f8da4b6a057a2d3de1b1',
 str(H/'freeze.json'):'2ae6334d6875a08cde8bca3f5176b5e062ab337656c876e2d3bd5210489a643c',
 str(C/'hol-remaining100-success-portable-outer-source-candidate-v2.json'):'53e59726ca38563e06efe46a7ecfb416821c855957a8177021ddf69e3350bd53',
 str(E/'hol-remaining100-success-portable-outer-source-freeze-collection-v2.json'):'7c0c6a74918ee22aeb6e9d0aaa35e8a485a0c256d8668261513119be27dae70e'}
for p,d in controls.items():raw(p,d)
author=json.loads(raw(H/'manifest.json'));assert len(author['checked_files'])==25
result=json.loads(raw(P/'narrow-results.json'));assert result['counts']=={'positive':3,'refusal':38,'structural':37} and result['total']==78
pins={**controls,**author['checked_files']}
for p,d in result['checked_files'].items():
 assert p not in pins or pins[p]==d
 pins[p]=d
for p,d in pins.items():raw(p,d)
collection=json.loads(raw(P/'narrow-tool-collection.json'))
assert collection['tool_result']['exit_code']==0 and collection['tool_result']['chunk_id']=='be9aa3'
assert json.loads(collection['tool_result']['output'])['counts']==result['counts']
for name in ('check-narrow.py','narrow-results.json','narrow-tool-collection.json','freeze-review.py'):
 pins[str(P/name)]=ref(P/name)['sha256']
oldreview=C/'hol-remaining100-success-portable-outer-independent-source-review-v1.json'
baseline=json.loads(raw(oldreview));assert baseline['source_review_passed'] is True and baseline['blocking_findings']==[]
report={'schema':'hol_remaining100_success_portable_outer_independent_source_review_v2','reviewer':'hol_outer_peer',
 'scope':'narrow independent SELF/REVIEW path-only successor source review with finite retained precommand failure metadata',
 'source_review_passed':True,'blocking_findings':[],'proof_acceptance':False,'full_port_complete':False,
 'execution_authorization':False,'compiler_launch_authorized':False,'actual_decoder_launch_authorized':False,
 'source':ref(H/'launcher.py'),'source_candidate':ref(C/'hol-remaining100-success-portable-outer-source-candidate-v2.json'),
 'source_manifest':ref(H/'manifest.json'),'source_freeze':ref(H/'freeze.json'),
 'source_freeze_collection':ref(E/'hol-remaining100-success-portable-outer-source-freeze-collection-v2.json'),
 'baseline_independent_source_review':ref(oldreview),'contract':ref(H/'CONTRACT.md'),
 'source_changes':['SELF','REVIEW'],'unchanged_function_count':17,'all_other_module_AST_unchanged':True,
 'baseline79_independent_and92_reproduced_source_checks_reused_by_exact_AST_conservation':True,
 'baseline_suites_rerun':False,'required_disposition_pin_count':9,'preserved_V1_template_pins':9,
 'successor_template_pin_count':10,'closed_disposition_field_count':12,'inert_command_argument_count':9,
 'checks':{'result':ref(P/'narrow-results.json'),'tool_collection':ref(P/'narrow-tool-collection.json'),'total':78,'counts':result['counts']},
 'failed_check_attempts':0,'all_test_attempts_retained':True,'checked_files':pins,
 'precommand_failure_root_disposition':result['root_failure_disposition'],
 'retained_actual_failure_collection':ref(E/'hol-remaining100-success-portable-root-launch-v1/tool-terminal-collection.json'),
 'failure_review':{'actual_direct_tool_exit_code':1,'actual_tool_chunk':'804e7a','session_id':None,
   'all_start_and_terminal_records_match':True,'exact_failed_command_bound':True,'exact_missing_historical_pin_count':3,
   'pure_validation_reproduces_source_disposition_pins_differ':True,
   'first_validation_line':320,'source_order_before_output_mkdir_and_Popen':True,
   'command_child_started':False,'receipt_created':False,
   'absent_destination_assertion_source':'root disposition; no independent current-state probe',
   'root_asserts_archive_history_unchanged_since72360':True},
 'actual_operational_execution':False,'live_process_resource_or_absence_probe':False,'archive_or_payload_read':False,
 'proof_toolchain_compiler_lock_or_git_operation':False,
 'remaining_requirements':['root prevalidate merged pin map against inert template and exact source',
   'fresh root one-shot serial disposition after completed preparation',
   'fresh strict complete historical scan and resource admission',
   'complete actual request/start/polls/terminal and receipt/output verification',
   'independent actual byte reconstruction review'],
 'historical_leaders':235,'historical_controls':18,'historical_record_is_live_absence':False,
 'original42729_terminal_gap_repaired':False,'original42729_parent_exit_gap_repaired':False,
 'accepted_mathematical_prefix_changed':False}
save(REPORT,report);pins={**pins,str(REPORT):ref(REPORT)['sha256']}
manifest={'schema':'hol_remaining100_success_portable_outer_independent_source_manifest_v2','checked_files':pins,
 'file_count':len(pins),'source_review_passed':True,'blocking_findings':[],'execution_authorization':False,
 'actual_operational_execution':False,'proof_acceptance':False,'full_port_complete':False}
for p,d in pins.items():raw(p,d)
save(P/'manifest.json',manifest)
freeze={'schema':'hol_remaining100_success_portable_outer_independent_source_freeze_v2','source':ref(H/'launcher.py'),
 'report':ref(REPORT),'manifest':ref(P/'manifest.json'),'source_review_passed':True,'blocking_findings':[],
 'execution_authorization':False,'actual_operational_execution':False,'proof_acceptance':False,'full_port_complete':False}
save(P/'freeze.json',freeze)
for p,d in pins.items():raw(p,d)
print(json.dumps({'report':ref(REPORT),'manifest':ref(P/'manifest.json'),'freeze':ref(P/'freeze.json'),
 'file_count':len(pins),'source_review_passed':True,'blocking_findings':[],'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
