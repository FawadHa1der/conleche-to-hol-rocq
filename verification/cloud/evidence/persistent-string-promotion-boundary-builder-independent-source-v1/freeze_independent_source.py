"""Freeze this finite independent SOURCE review; never dereference runtime maps."""
import hashlib
import json
from pathlib import Path

ROOT=Path('/workspace/conleche-to-hol-rocq')
C=ROOT/'verification/cloud';E=C/'evidence'
SOURCE=E/'persistent-string-promotion-boundary-builder-source-v1'
HERE=E/'persistent-string-promotion-boundary-builder-independent-source-v1'
REVIEW=C/'persistent-string-promotion-boundary-builder-independent-source-review-v1.json'
EXPECTED={
 SOURCE/'manifest.json':'6fd8c96ea32681b66e71eedb5ba0a15ffd9e4bc8300d6b473d155bd0a8c35d9a',
 SOURCE/'freeze.json':'5b26e70b15e836dccf90881a3f578f83c40a71d09dd5c0b785a88aba5d28bd0b',
 SOURCE/'materialize_boundary.py':'917a3aa73b133d580765bf58b9c7577ae9d7e403cb9e6849b9541cfc9b353bff',
 C/'persistent-string-promotion-boundary-builder-source-candidate-v1.json':'3765d07624f9fdd4941ea761323d2cc93139640d9090f19abdda0a381b306814',
 HERE/'history-caps/review.json':'47f7eff41170ac395c3b4c2eb91a8c3c16f24f4fa46aeac38dc50bec22ccf715',
 HERE/'history-caps/manifest.json':'09852e108ae61a6878e8d9cd9d99251ca85bae4ca0f775e04dc514fd71035d41',
 HERE/'history-caps/freeze.json':'b3ce85733cb260b82d4653d6c73ca4490887bf54d123c40f744bae1c9be2fe69',
 E/'hol-remaining100-success-preservation-outer-source-v2/outer-command-template.json':'4c7231499bfc9c9941fa8b5cddc677b981e740f16e543375ab26f7e2ac96bace',
}
def sha(raw):return hashlib.sha256(raw).hexdigest()
def read(path,expected=None):
 raw=Path(path).read_bytes()
 if expected is not None:assert sha(raw)==expected,str(path)
 return raw
def descriptor(path):return {'path':str(path),'sha256':sha(read(path))}
def save(path,value):
 with path.open('xb')as stream:stream.write((json.dumps(value,indent=2,sort_keys=True)+'\n').encode())
pins={}
def bind(path,expected=None,byte_count=None):
 raw=read(path,expected)
 if byte_count is not None:assert len(raw)==byte_count
 key=str(path);value=sha(raw)
 assert key not in pins or pins[key]==value
 pins[key]=value
 return raw
for path,h in EXPECTED.items():bind(path,h)
author=json.loads(read(SOURCE/'manifest.json'))
for path,row in author['files'].items():bind(SOURCE/path,row['sha256'],row['bytes'])
for path,h in author['source_dependencies'].items():bind(Path(path),h)
prior=json.loads(read(SOURCE/'independent-source-evidence-refs.json'))
for path,row in prior['files'].items():bind(Path(path),row['sha256'],row['bytes'])
for path in sorted(HERE.rglob('*')):
 if path.is_file():
  assert path.name not in ('manifest.json','freeze.json') or path.parent==HERE/'history-caps'
  bind(path)
history=json.loads(read(HERE/'history-caps/review.json'))
assert history['source_review_passed_within_scope'] is True and history['blocking_findings']==[]
checks=json.loads(read(HERE/'independent-tests-attempt01/test_complete_collection.py.stdout'))
order=json.loads(read(HERE/'independent-tests-attempt01/verify_reproduction_order.py.stdout'))
assert checks['all_passed']is True and checks['check_count']==35
assert order['all_188_source_cases_reproduced']is True
review={
 'schema':'persistent_string_promotion_boundary_builder_independent_source_review_v1',
 'reviewer':'v8_materializer_peer','source':descriptor(SOURCE/'materialize_boundary.py'),
 'source_candidate':descriptor(C/'persistent-string-promotion-boundary-builder-source-candidate-v1.json'),
 'source_manifest':descriptor(SOURCE/'manifest.json'),'source_freeze':descriptor(SOURCE/'freeze.json'),
 'source_review_passed':True,'blocking_findings':[],
 'review_scope':'finite source and fictional component/composition checks only; frozen V1 outer contract only',
 'checked_files':dict(sorted(pins.items())),
 'author_case_count':188,'independent_case_count':76,
 'complete_collection_checks':descriptor(HERE/'independent-tests-attempt01/test_complete_collection.py.stdout'),
 'history_caps_review':descriptor(HERE/'history-caps/review.json'),
 'author_reproduction_order_resolution':descriptor(HERE/'independent-tests-attempt01/verify_reproduction_order.py.stdout'),
 'review_narrative':descriptor(HERE/'REVIEW.md'),
 'full_V6_recipe_and_predecessors_preserved':True,'full_auditor_bundle_predicates_preserved':True,
 'full_source_bound_20_field_absence_and_13_field_projection_preserved':True,
 'all_receipt_parent_control_coverage_preserved':True,'full_26_field_V8_validator_preserved':True,
 'full_11_field_decoder_tool_collection_preserved':True,'exact_V2_worker_and_V1_outer_contracts_preserved':True,
 'input_limits_unchanged':{'files':8192,'leaf_bytes':256*2**20,'total_bytes':2*2**30},
 'mandatory_whole_input_cannot_be_replaced_by_parts':True,
 'all_source_test_attempts_preserved':True,'production_predicate_spies_used':False,
 'full_actual_or_fictional_boundary_validated':False,
 'future_V2_outer_compatible_without_successor_review':False,
 'actual_runtime_metadata_or_archive_parts_read':False,'physical_identity_or_current_absence_observed':False,
 'actual_guard_invoked':False,'compiler_launch_authorized':False,'execution_authorization':False,
 'proof_acceptance':False,'full_port_complete':False,
}
save(REVIEW,review);bind(REVIEW)
manifest={'schema':'persistent_string_promotion_boundary_builder_independent_source_manifest_v1',
 'checked_files':dict(sorted(pins.items())),'file_count':len(pins),
 'file_bytes':sum(len(read(Path(p),h))for p,h in pins.items()),
 'source_review_passed':True,'source_only':True,'execution_authorization':False,
 'proof_acceptance':False,'full_port_complete':False}
save(HERE/'manifest.json',manifest)
freeze={'schema':'persistent_string_promotion_boundary_builder_independent_source_freeze_v1',
 'source':descriptor(SOURCE/'materialize_boundary.py'),'review':descriptor(REVIEW),
 'manifest':descriptor(HERE/'manifest.json'),'author_case_count':188,'independent_case_count':76,
 'source_review_passed':True,'actual_boundary_validated':False,'execution_authorization':False,
 'proof_acceptance':False,'full_port_complete':False}
save(HERE/'freeze.json',freeze)
for path,h in pins.items():assert sha(read(Path(path)))==h
print(json.dumps({'review':descriptor(REVIEW),'manifest':descriptor(HERE/'manifest.json'),
 'freeze':descriptor(HERE/'freeze.json'),'file_count':len(pins),'all_rehashed':True,
 'source_only':True,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
