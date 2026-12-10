"""Seal V2 independent SOURCE evidence without opening runtime whitelist targets."""
import ast
import hashlib
import json
from pathlib import Path

ROOT=Path('/workspace/conleche-to-hol-rocq');C=ROOT/'verification/cloud';E=C/'evidence'
SOURCE=E/'persistent-string-promotion-boundary-builder-source-v2'
PRIOR=E/'persistent-string-promotion-boundary-builder-independent-source-v1'
HERE=E/'persistent-string-promotion-boundary-builder-independent-source-v2'
REVIEW=C/'persistent-string-promotion-boundary-builder-independent-source-review-v2.json'
EXPECTED={
 SOURCE/'materialize_boundary.py':'c0a124febe5343c087ab963fe3804a7c720226b9bbc939aad1f52aa576892d9b',
 SOURCE/'manifest.json':'b59a8b08e7ce26c045d3973fed10e7bd4cc19c258f9e9d26fc03e38331ba3da0',
 SOURCE/'freeze.json':'06def9723a11f21cbc71d9ea6bc37192002b85e0f4555acf92e787e5cf3fd7da',
 C/'persistent-string-promotion-boundary-builder-source-candidate-v2.json':'8093c541aa08789ab5f2df807facb6cbf3e25b203c6f632cb027c88bcf707297',
 C/'persistent-string-promotion-boundary-builder-independent-source-review-v1.json':'5f83aa2e91bcd7c704869956e3a27af95ad642d5d1bd760dcb9df57951284b71',
 PRIOR/'manifest.json':'633e52c418873c606ffca215fc3e24ee16763e63836ecd94267873c2085388ba',
 PRIOR/'freeze.json':'c3e7ca49598ead9cfd3982e2ccbc16a235fc4753441f7957b54546bccf82e8c5',
 E/'persistent-string-promotion-boundary-builder-independent-source-freeze-collection-v1.json':'37b8c99a2f5f7c0f114a67af4b62022c1bfa404cb2aaf46917db7d9b19991edc',
 HERE/'history-caps/review.json':'a66acc8dc574381a60ea5d61662b15ad33ad0473f35522c39e356cbb8dfd0ed9',
 HERE/'history-caps/manifest.json':'de4f9a181162b35eb716212a0e8289292d0ad061b5f9cd33e8a2d61db92ce703',
 HERE/'history-caps/freeze.json':'b64344f53ad00116cf341c801d36e7017e5c4a257207bf00451c53260d375006',
}
def sha(raw):return hashlib.sha256(raw).hexdigest()
def read(path,expected=None):
 raw=Path(path).read_bytes()
 if expected is not None:assert sha(raw)==expected,str(path)
 return raw
def descriptor(path):return {'path':str(path),'sha256':sha(read(path))}
def save(path,value):
 with path.open('xb')as f:f.write((json.dumps(value,indent=2,sort_keys=True)+'\n').encode())
pins={}
def bind(path,expected=None,size=None):
 raw=read(path,expected)
 if size is not None:assert len(raw)==size
 path=str(path);h=sha(raw)
 assert path not in pins or pins[path]==h
 pins[path]=h
 return raw
for p,h in EXPECTED.items():bind(p,h)
prior=json.loads(read(PRIOR/'manifest.json'))
for p,h in prior['checked_files'].items():bind(Path(p),h)
author=json.loads(read(SOURCE/'manifest.json'))
for p,row in author['files'].items():bind(SOURCE/p,row['sha256'],row['bytes'])
for p,h in author['source_dependencies'].items():bind(Path(p),h)
for p in sorted(HERE.rglob('*')):
 if p.is_file():
  assert p.name not in ('manifest.json','freeze.json')or p.parent==HERE/'history-caps'
  bind(p)
checks=json.loads(read(HERE/'source-checks-attempt01/report.json'))
assert checks['all_passed']is True and [x['check_count']for x in checks['results']]==[65,36,51,36,29,37]
collection=json.loads(read(HERE/'complete-collection-attempt01.stdout'))
assert collection['all_passed']is True and collection['check_count']==35
ast_review=json.loads(read(HERE/'history-caps/review.json'))
assert ast_review['source_review_passed_within_scope']is True and ast_review['blocking_findings']==[]
assert ast_review['check_count']==16 and ast_review['normalized_entire_module_ast_equals_v1']is True
# Static outer conservation, reading only pinned source files already authenticated.
a=ast.parse(read(E/'hol-remaining100-success-portable-outer-source-v1/launcher.py'))
b=ast.parse(read(E/'hol-remaining100-success-portable-outer-source-v2/launcher.py'))
assert len(a.body)==len(b.body)==63
delta=[]
for x,y in zip(a.body,b.body):
 if ast.dump(x,include_attributes=False)!=ast.dump(y,include_attributes=False):
  assert isinstance(x,ast.Assign)and isinstance(y,ast.Assign)
  delta.append([n.id for n in x.targets if isinstance(n,ast.Name)])
assert delta==[['SELF'],['REVIEW']]
review={'schema':'persistent_string_promotion_boundary_builder_independent_source_review_v2',
 'reviewer':'v8_materializer_peer','source':descriptor(SOURCE/'materialize_boundary.py'),
 'source_candidate':descriptor(C/'persistent-string-promotion-boundary-builder-source-candidate-v2.json'),
 'source_manifest':descriptor(SOURCE/'manifest.json'),'source_freeze':descriptor(SOURCE/'freeze.json'),
 'prior_independent_source_review':descriptor(C/'persistent-string-promotion-boundary-builder-independent-source-review-v1.json'),
 'source_review_passed':True,'blocking_findings':[],
 'review_scope':'narrow V1-to-V2 source successor, fictional byte predicates and retained full validation composition',
 'checked_files':dict(sorted(pins.items())),'author_case_count':217,'independent_successor_case_count':88,
 'inherited_V1_independent_case_count':76,'unchanged_existing_definitions':25,'changed_existing_definitions':3,'new_pure_definitions':2,
 'normalized_entire_module_AST_equals_V1':True,'outer_AST_changes_only_SELF_and_REVIEW':True,
 'source_reproduction':descriptor(HERE/'source-checks-attempt01/report.json'),
 'complete_collection_checks':descriptor(HERE/'complete-collection-attempt01.stdout'),
 'AST_conservation_review':descriptor(HERE/'history-caps/review.json'),'review_narrative':descriptor(HERE/'REVIEW.md'),
 'new_precommand_control_count':12,'actual_precommand_control_map_dereferenced':False,
 'fixture_only_whitelist_pin_rebinding_explicit':True,'production_predicate_spies_used':False,
 'full_V6_recipe_predecessor_and_auditor_predicates_preserved':True,
 'complete_20_to_13_absence_and_26_field_gate_protocols_preserved':True,
 'all_receipt_parent_control_coverage_preserved':True,'complete_11_field_tool_collection_preserved':True,
 'full_actual_or_fictional_boundary_validated':False,'physical_identity_or_current_absence_observed':False,
 'all_test_failures_and_prior_source_preserved':True,'actual_guard_invoked':False,
 'actual_runtime_metadata_archive_or_parts_read':False,'compiler_launch_authorized':False,'execution_authorization':False,
 'proof_acceptance':False,'full_port_complete':False}
save(REVIEW,review);bind(REVIEW)
manifest={'schema':'persistent_string_promotion_boundary_builder_independent_source_manifest_v2',
 'checked_files':dict(sorted(pins.items())),'file_count':len(pins),'file_bytes':sum(len(read(p,h))for p,h in pins.items()),
 'source_review_passed':True,'source_only':True,'actual_boundary_validated':False,
 'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
save(HERE/'manifest.json',manifest)
freeze={'schema':'persistent_string_promotion_boundary_builder_independent_source_freeze_v2',
 'source':descriptor(SOURCE/'materialize_boundary.py'),'review':descriptor(REVIEW),'manifest':descriptor(HERE/'manifest.json'),
 'author_case_count':217,'independent_successor_case_count':88,'source_review_passed':True,
 'actual_boundary_validated':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
save(HERE/'freeze.json',freeze)
for p,h in pins.items():assert sha(read(p))==h
print(json.dumps({'review':descriptor(REVIEW),'manifest':descriptor(HERE/'manifest.json'),'freeze':descriptor(HERE/'freeze.json'),
 'file_count':len(pins),'all_rehashed':True,'source_only':True,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
