"""Freeze independent source-only V2 driver protocol evidence."""
from pathlib import Path
import hashlib
import json
E=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence')
P=E/'persistent-string-promotion-final-boundary-review-v2-protocol-peer-v1'
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save(p,value):
 with p.open('x')as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')
result=json.loads((P/'attempt01-stdout.json').read_text())
assert result['all_passed']is True and result['check_count']==125
pins=dict(result['source_pins'])
pins[str(E/'persistent-string-promotion-final-absence-source-v3/collector.py')]='79a99e9ce7cc32608148042bb069d8728119a59d1dae9741115fdbab8b954f8a'
for p,h in pins.items():assert digest(Path(p))==h
save(P/'review.json',dict(schema='persistent_string_promotion_final_boundary_driver_v2_independent_protocol_review_v1',
 reviewer='v8_materializer_peer/history_caps',scope='additive V2 driver delta and exact root preparation acceptance source protocol',
 source_review_passed_within_scope=True,blocking_findings=[],source_pins=pins,
 independent_check_count=125,successful_cases=17,refusal_cases=108,test_attempts=1,
 source_test_session=5113,source_test_terminal_collected=True,source_test_exit_code=0,
 unchanged_existing_definitions=17,changed_existing_definitions=4,added_definitions=1,
 authoritative_acceptance_fields=24,required_true_fields=4,required_false_fields=8,
 capsule_fields_unchanged=20,final_report_fields_unchanged=19,
 independent_capture_helper_review_claimed=False,full_production_preparation_or_boundary_claimed=False,
 actual_root_acceptance_or_preparation_read=False,actual_process_resource_scan_or_gate_operation=False,
 operational_clearance_granted=False,execution_authorization=False,compiler_launch_authorized=False,
 proof_acceptance=False,full_port_complete=False))
files={str(p):dict(bytes=p.stat().st_size,sha256=digest(p))for p in sorted(P.iterdir())if p.is_file()and p.name not in('manifest.json','freeze.json')}
save(P/'manifest.json',dict(schema='persistent_string_promotion_final_boundary_driver_v2_independent_protocol_manifest_v1',
 files=files,source_pins=pins,source_only=True,actual_boundary_validated=False,
 execution_authorization=False,proof_acceptance=False,full_port_complete=False))
save(P/'freeze.json',dict(schema='persistent_string_promotion_final_boundary_driver_v2_independent_protocol_freeze_v1',
 manifest=dict(path=str(P/'manifest.json'),sha256=digest(P/'manifest.json')),review=dict(path=str(P/'review.json'),sha256=digest(P/'review.json')),
 file_count=len(files),independent_check_count=125,actual_boundary_validated=False,
 execution_authorization=False,proof_acceptance=False,full_port_complete=False))
print(json.dumps({name:digest(P/name)for name in('review.json','manifest.json','freeze.json')},sort_keys=True))
