"""Freeze own additive static evidence; no whitelist dereference."""
from pathlib import Path
import hashlib
import json
P=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-builder-independent-source-v2/history-caps')
def h(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save(p,value):
 with p.open('x') as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')
result=json.loads((P/'attempt02-stdout.json').read_text())
assert result['all_passed'] is True and result['check_count']==16
for p,sha in result['source_pins'].items():assert h(Path(p))==sha
review=dict(schema='persistent_string_promotion_boundary_builder_v2_independent_ast_review_v1',
 reviewer='v8_materializer_peer/history_caps',scope='exact V1-to-V2 AST conservation only',
 source_review_passed_within_scope=True,blocking_findings=[],source_pins=result['source_pins'],
 check_count=16,unchanged_existing_definition_count=25,changed_existing_definition_count=3,
 added_definition_count=2,unchanged_import_count=9,unchanged_assignment_count=10,
 source_reference_substitution_count=3,source_reference_addition_count=1,
 normalized_entire_module_ast_equals_v1=True,failed_checker_attempts_preserved=True,
 source_attempt_count=2,whitelist_targets_read=False,root_failure_record_read=False,
 actual_boundary_validated=False,execution_authorization=False,compiler_launch_authorized=False,
 proof_acceptance=False,full_port_complete=False)
save(P/'review.json',review)
files={str(p):dict(bytes=p.stat().st_size,sha256=h(p)) for p in sorted(P.iterdir()) if p.is_file() and p.name not in ('manifest.json','freeze.json')}
save(P/'manifest.json',dict(schema='persistent_string_promotion_boundary_builder_v2_independent_ast_manifest_v1',files=files,source_pins=result['source_pins'],source_only=True,actual_boundary_validated=False,execution_authorization=False,proof_acceptance=False,full_port_complete=False))
save(P/'freeze.json',dict(schema='persistent_string_promotion_boundary_builder_v2_independent_ast_freeze_v1',manifest=dict(path=str(P/'manifest.json'),sha256=h(P/'manifest.json')),review=dict(path=str(P/'review.json'),sha256=h(P/'review.json')),file_count=len(files),source_only=True,actual_boundary_validated=False,execution_authorization=False,proof_acceptance=False,full_port_complete=False))
print(json.dumps({name:h(P/name) for name in ('review.json','manifest.json','freeze.json')},sort_keys=True))
