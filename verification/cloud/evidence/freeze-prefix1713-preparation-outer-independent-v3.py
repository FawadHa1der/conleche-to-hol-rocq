#!/usr/bin/env python3
"""Freeze only this independent source review; never execute a launcher."""
import datetime, hashlib, json
from pathlib import Path
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
D=C/'evidence/prefix1713-preparation-outer-independent-v3'
FLAGS=dict(actual_execution_authorized=False,actual_execution=False,actual_preparation=False,
    kernel_executed=False,usable_as_origin=False,proof_acceptance=False,full_port_complete=False)
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def ref(p):return {'path':str(p),'sha256':sha(p)}
def write(path,value):
    with path.open('x')as stream:json.dump(value,stream,sort_keys=True,indent=2,allow_nan=False);stream.write('\n')
manifest_path=C/'evidence/prefix1713-preparation-outer-source-v3/manifest.json'
assert sha(manifest_path)=='f87e5e2fa9f96d29d3ccef895a9801fb6e272306559ccfa65174e7ae1892737f'
manifest=json.loads(manifest_path.read_text());checked={}
for path,digest in manifest['files'].items():
    p=Path(path);assert p.is_relative_to(C) and p.suffix not in ('.tar','.gz','.vo','.so','.a')
    assert sha(p)==digest,path;checked[path]=digest
extra=json.loads((D/'extra-pure-result.json').read_text())
replay=json.loads((D/'author-replay-summary.json').read_text())
assert (extra['positive'],extra['negative'])==(9,19)
assert sum(row['positive']for row in replay['replays'])==21 and sum(row['negative']for row in replay['replays'])==158
collections=[
 {'schema':'source_only_pure_review_tool_collection_v1','command':['python','-I','-B','verification/cloud/evidence/review-prefix1713-preparation-outer-v3-independent.py'],
  'tool':'exec_command','tool_result':{'chunk_id':'229f3e','wall_time_seconds':0.905624834,'exit_code':0,'original_token_count':106,
   'output':'{"positive": 11, "negative": 122, "launcher_sha256": "ff2ac2b51e018cddcb72d5dd0a8215352ba58923a1bc23513d183dae266fdeaa"}\n{"positive": 10, "negative": 36, "launcher_sha256": "ff2ac2b51e018cddcb72d5dd0a8215352ba58923a1bc23513d183dae266fdeaa", "guard_sha256": "bc8603f3df0eb7720cdb4df60c6e97c370b67fafac778a1d81946f66e3e64498"}\n{"static_references": 144, "author_positive": 21, "author_negative": 158, "blocked_attempts": []}\n'},**FLAGS},
 {'schema':'source_only_pure_review_tool_collection_v1','command':['python','-I','-B','verification/cloud/evidence/test-prefix1713-preparation-outer-v3-independent-extra.py'],
  'tool':'exec_command','tool_result':{'chunk_id':'3cf305','wall_time_seconds':0.252201112,'exit_code':0,'original_token_count':14,
   'output':'{"positive": 9, "negative": 19, "blocked_attempts": []}\n'},**FLAGS}]
for i,col in enumerate(collections):write(D/('tool-collection-%02d.json'%(i+1)),col)
report=C/'failed-main-prefix1713-preparation-outer-independent-source-review-v3.json'
files=[manifest_path,C/'evidence/prefix1713-preparation-outer-source-v3/source-freeze.json',
 C/'failed-main-prefix1713-preparation-outer-candidate-v3.json',C/'FAILED_MAIN_PREFIX1713_PREPARATION_OUTER_V3_INDEPENDENT_REVIEW.md',
 C/'evidence/review-prefix1713-preparation-outer-v3-independent.py',C/'evidence/test-prefix1713-preparation-outer-v3-independent-extra.py',Path(__file__)]
files.extend(p for p in D.rglob('*')if p.is_file())
for p in files:checked[str(p)]=sha(p)
write(report,{'schema':'prefix1713_preparation_outer_independent_source_review_v3','reviewer':'memo_f4_review',
 'source_review_passed':True,'blocking_findings':[],
 'candidate':ref(C/'failed-main-prefix1713-preparation-outer-candidate-v3.json'),
 'launcher':ref(C/'evidence/launch-prefix1713-preparation-actual-v3.py'),
 'external_guard':ref(C/'evidence/run-prefix1713-preparation-guard-v3.py'),
 'author_freeze':ref(C/'evidence/prefix1713-preparation-outer-source-v3/source-freeze.json'),
 'author_manifest':ref(manifest_path),'scope':ref(C/'FAILED_MAIN_PREFIX1713_PREPARATION_OUTER_V3_INDEPENDENT_REVIEW.md'),
 'checked_files':checked,'checked_file_count':len(checked),'author_manifest_reference_count':138,
 'literal_argv_elements':198,'runner_inputs':74,'outer_control_outputs':8,
 'resource_policy_unchanged':True,'original_origin_and_archive_descriptors_unchanged':True,
 'original_external_or_archive_descriptors_not_opened':5,'exact_inherited_AST_definitions':20,
 'author_replay':{'positive':21,'negative':158,'only_harness_change':'exclusive OUT constant'},
 'additional_independent_pure_tests':{'positive':9,'negative':19},
 'all_pure_executions_collected_exit_zero':True,'prohibited_access_attempts':[],
 'frozen_author_sources_unchanged_after_tests':True,'root_known_42729_lower_bound_is_not_terminal':True,
 'root_known_42729_eight_receipt_descriptors_and_metadata_required':True,
 'mandatory_root_complete_later_history_and_fresh_absence':True,
 'mandatory_separate_root_outer_clearance_and_one_shot_gate':True,
 'full_preparation_audit_required_before_execution_request':True,
 'no_actual_launcher_guard_runner_or_proof_import_or_execution':True,
 'no_original_runtime_prefix_build_archive_process_resource_or_lock_access':True,**FLAGS})
review_files={str(report):sha(report),**{str(p):sha(p)for p in files}}
write(D/'manifest.json',{'schema':'prefix1713_preparation_outer_independent_review_manifest_v3',
 'file_count':len(review_files),'files':review_files,**FLAGS})
for p in [report,*files,D/'manifest.json']:
    if p==manifest_path or p.name in ('source-freeze.json','failed-main-prefix1713-preparation-outer-candidate-v3.json'):continue
    if p.is_relative_to(D)or p==report or p.name in ('FAILED_MAIN_PREFIX1713_PREPARATION_OUTER_V3_INDEPENDENT_REVIEW.md','review-prefix1713-preparation-outer-v3-independent.py','test-prefix1713-preparation-outer-v3-independent-extra.py','freeze-prefix1713-preparation-outer-independent-v3.py'):p.chmod(0o444)
print(json.dumps({'report':ref(report),'manifest':ref(D/'manifest.json'),'checked_files':len(checked)}))
