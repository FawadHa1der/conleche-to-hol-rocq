#!/usr/bin/env python3
"""Repository source/evidence-only packet freeze; no launcher imports."""
import ast
import hashlib
import json
from pathlib import Path

ROOT=Path('/workspace/conleche-to-hol-rocq')
C=ROOT/'verification/cloud'
E=C/'evidence'
OUT=E/'prefix1713-preparation-outer-source-v3'
OUT.mkdir()
def read(path):
    path=Path(path);assert path.is_relative_to(ROOT) and path.suffix!='.gz'
    return path.read_bytes()
def sha(path):return hashlib.sha256(read(path)).hexdigest()
def ref(path):return {'path':str(path),'sha256':sha(path)}
def save(path,value):
    with Path(path).open('x')as stream:json.dump(value,stream,sort_keys=True,indent=2);stream.write('\n')
FLAGS={'actual_preparation':False,'actual_execution':False,'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False}
recipe=C/'failed-main-prefix1713-preparation-launch-candidate-v3.json'
execute=C/'failed-main-prefix1713-execute-launch-candidate-v3.json'
review=C/'failed-main-prefix1713-root-launch-candidate-review-v3.json'
assert sha(recipe)=='fc0a88924b5a3b0a0df8e4e660df63f45067ce9cd252982b87a80183b8a514a0'
assert sha(execute)=='27c47fdf6823381c19b3b641dfcd8281b21f274e4866469c5ef7da0c00a050f1'
assert sha(review)=='882da03661aa844dee01f505d431983890f48330fe40f5d242bfe1252f8cdb47'
plan=json.loads(read(recipe));root_review=json.loads(read(review))
assert len(plan['command_argv'])==198 and len(plan['runner_input_paths'])==74 and len(plan['runner_expected_output_paths'])==8
launcher=E/'launch-prefix1713-preparation-actual-v3.py';guard=E/'run-prefix1713-preparation-guard-v3.py'
assert sha(launcher)=='ff2ac2b51e018cddcb72d5dd0a8215352ba58923a1bc23513d183dae266fdeaa'
assert sha(guard)=='bc8603f3df0eb7720cdb4df60c6e97c370b67fafac778a1d81946f66e3e64498'
known=E/'hol-remaining100-actual-launch-v6/root-known-command-lower-bound-v1.json'
assert sha(known)=='24e7d85d0f4759ea1f70133e1431f6a523d46f34a259e093f30456fe62c97cc6'
tests=[E/'prefix1713-preparation-outer-v3-bound42729-pure-tests/result.json',E/'prefix1713-preparation-outer-v3-flow-guard-bound42729-tests/result.json']
rows=[json.loads(read(path))for path in tests]
assert sum(row['positive']for row in rows)==21 and sum(row['negative']for row in rows)==158
assert all(row['launcher_sha256']==sha(launcher)for row in rows)
candidate=C/'failed-main-prefix1713-preparation-outer-candidate-v3.json'
scope=C/'FAILED_MAIN_PREFIX1713_PREPARATION_OUTER_V3_SCOPE.md'
value={'schema':'prefix1713_preparation_outer_source_candidate_v3','status':'source_only_pending_independent_and_root_outer_review',
    'launcher':ref(launcher),'external_same_buffer_preimport_guard':ref(guard),'scope':ref(scope),
    'preparation_recipe':ref(recipe),'execute_template_unchanged':ref(execute),'root_recipe_clearance':ref(review),
    'known_HOL42729_first_eight_lower_bound':ref(known),'known_HOL42729_complete_terminal_history':None,
    'outer_source_clearance':None,'root_one_shot_gate':None,'actual_session':None,'actual_request_sha256':None,
    'actual_preflight_sha256':None,'actual_environment_sha256':None,'launchable':False,
    'command_argv':plan['command_argv'],'runner_input_paths':plan['runner_input_paths'],
    'runner_expected_output_paths':plan['runner_expected_output_paths'],'resource_policy':plan['outer_policy'],
    'fresh_destinations':{'build':plan['build'],'evidence':plan['outer_evidence'],'log':plan['outer_log'],'outer_evidence':plan['outer_launch_evidence']},
    'baseline_session':2664,'baseline_groups':124,'baseline_raw_observations':189,'mandatory_later_session':42729,
    'known_eight_receipt_path_hash_and_metadata_enforced':True,'root_complete_later_job_and_receipt_attestation_required':True,
    'root_source_clearance_schema':'prefix1713_preparation_outer_root_source_review_v3',
    'root_gate_schema':'prefix1713_preparation_root_one_shot_gate_v3',
    'root_absence_schema':'prefix1713_preparation_root_one_shot_absence_v3',
    'other_unknown_job_precommand_diagnosis_schema':'prefix1713_root_precommand_refusal_v1',
    'complete_independent_preparation_audit_required_before_execute':True,'outer_outputs_only_eight_control_files':True,
    'source_verification_does_not_establish_actual_runtime_identity':True,'no_outer_shared_lock':True,'no_automatic_retry':True,
    'pure_validation_results':[ref(path)for path in tests],**FLAGS}
save(candidate,value)
files={}
def bind(path,digest=None):
    path=Path(path);actual=sha(path)
    if digest is not None:assert actual==digest,(str(path),actual,digest)
    files[str(path)]=actual
for path,digest in root_review['checked_files'].items():bind(path,digest)
for path in [recipe,execute,review,known,candidate,scope,launcher,guard,Path(__file__),
    E/'assemble-prefix1713-preparation-outer-v3.py',E/'prefix1713-preparation-outer-v3-new-functions.py',
    E/'prefix1713-preparation-outer-v3-assembly.json',E/'test-prefix1713-preparation-outer-v3.py',
    E/'test-prefix1713-preparation-outer-v3-flow-guard.py',E/'prefix1713-preparation-outer-v3-final-test-collections.json',
    E/'prefix1713-preparation-outer-v3-draft1-success-collections.json',E/'prefix1713-preparation-outer-v3-draft2-success-collections.json',
    E/'prefix1713-preparation-outer-v3-test-attempt01.json',E/'prefix1713-preparation-outer-v3-flow-guard-attempt01.json',
    E/'test-prefix1713-preparation-outer-v3-attempt01.py',E/'test-prefix1713-preparation-outer-v3-flow-guard-attempt01.py',
    E/'launch-hol-remaining100-actual-v6.py',C/'hol_remaining100_snapshot_v2.py',C/'linux_job.py',*tests]:bind(path)
for name in ['prefix1713-preparation-outer-v3-prior-draft-unknown42729','prefix1713-preparation-outer-v3-prior-draft-countonly42729',
    'prefix1713-preparation-outer-v3-pure-tests','prefix1713-preparation-outer-v3-flow-guard-tests',
    'prefix1713-preparation-outer-v3-confirmed42729-pure-tests','prefix1713-preparation-outer-v3-flow-guard-confirmed42729-tests']:
    for path in sorted((E/name).iterdir()):assert path.is_file();bind(path)
assembly=json.loads(read(E/'prefix1713-preparation-outer-v3-assembly.json'))
tree=ast.parse(read(launcher));defs={n.name:n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
for name,digest in assembly['inherited_exact_ast_sha256'].items():assert hashlib.sha256(ast.dump(defs[name],include_attributes=False).encode()).hexdigest()==digest
assert len(assembly['inherited_exact_ast_sha256'])==20
validation=OUT/'pure-validation.json'
save(validation,{'schema':'prefix1713_preparation_outer_source_validation_v3','positive':21,'negative':158,
    'exact_test_terminal_collections':ref(E/'prefix1713-preparation-outer-v3-final-test-collections.json'),
    'test_results':[ref(path)for path in tests],'twenty_inherited_ASTs_identical':True,
    'all_92_root_recipe_refs_rechecked':len(root_review['checked_files'])==92,
    'actual_launcher_or_guard_import_or_execution':False,'actual_runtime_or_payload_reads':False,
    'prior_drafts_and_two_harness_only_failures_retained':True,**FLAGS});bind(validation)
snap=OUT/'source-snapshots';snap.mkdir()
for path in [launcher,guard,scope,E/'prefix1713-preparation-outer-v3-new-functions.py',E/'test-prefix1713-preparation-outer-v3.py',E/'test-prefix1713-preparation-outer-v3-flow-guard.py']:
    destination=snap/path.name
    with destination.open('xb')as stream:stream.write(read(path))
    bind(destination)
manifest=OUT/'manifest.json'
save(manifest,{'schema':'prefix1713_preparation_outer_source_manifest_v3','files':files,'file_count':len(files),**FLAGS})
freeze=OUT/'source-freeze.json'
save(freeze,{'schema':'prefix1713_preparation_outer_source_freeze_v3','manifest':ref(manifest),'candidate':ref(candidate),
    'launcher':ref(launcher),'external_guard':ref(guard),'pure_validation':ref(validation),
    'scope':'Source-only freeze for independent review; no concrete root gate or launch authorization.',**FLAGS})
print(json.dumps({'candidate':ref(candidate),'source_freeze':ref(freeze),'manifest':ref(manifest),'pure_validation':ref(validation),'file_count':len(files)}))
