"""Freeze only this independent source/interface review and its named source pins."""
from pathlib import Path
import hashlib
import json
P=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-builder-v4-closure-peer-v1')
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save(p,value):
 with p.open('x')as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')
test=json.loads((P/'attempt01-stdout.json').read_text())
assert test['all_passed']is True and test['check_count']==55
for p,h in test['source_pins'].items():assert digest(Path(p))==h
old=test['superseded_getter_text'].encode()
assert hashlib.sha256(old).hexdigest()=='e2e383d4b9fe68838af79e585c3e126467cffd990c88bcf6611e0014536ecf54'
with(P/'superseded-prepared-snapshot-access.py.txt').open('xb')as f:f.write(old)
save(P/'review.json',dict(schema='persistent_string_promotion_v4_adapter_closure_independent_interface_review_v1',
 reviewer='v8_materializer_peer/history_caps',scope='draft retained-snapshot and shared observed-input closure interface only',
 source_review_passed_within_scope=True,blocking_findings=[],source_pins=test['source_pins'],
 independent_check_count=55,successful_cases=20,refusal_cases=35,source_test_attempts=1,
 old_saved_copy_alias_witness_preserved=True,updated_getter_refuses_witness=True,
 full_generated_v4_materializer_review_pending=True,full_v9_dispatch_review_claimed=False,
 dictionary_fixture_scope=test['dictionary_fixture_scope'],true_buffer_fixture_scope=test['true_buffer_fixture_scope'],
 actual_python_bytes_read=False,actual_alias_observed=False,actual_prepare_materialize_or_gate_executed=False,
 execution_authorization=False,compiler_launch_authorized=False,proof_acceptance=False,full_port_complete=False))
files={str(p):dict(bytes=p.stat().st_size,sha256=digest(p))for p in sorted(P.iterdir())if p.is_file()and p.name not in('manifest.json','freeze.json')}
save(P/'manifest.json',dict(schema='persistent_string_promotion_v4_adapter_closure_independent_interface_manifest_v1',
 files=files,source_pins=test['source_pins'],source_only=True,full_generated_v4_materializer_review_pending=True,
 execution_authorization=False,proof_acceptance=False,full_port_complete=False))
save(P/'freeze.json',dict(schema='persistent_string_promotion_v4_adapter_closure_independent_interface_freeze_v1',
 manifest=dict(path=str(P/'manifest.json'),sha256=digest(P/'manifest.json')),review=dict(path=str(P/'review.json'),sha256=digest(P/'review.json')),
 file_count=len(files),independent_check_count=55,full_generated_v4_materializer_review_pending=True,
 execution_authorization=False,proof_acceptance=False,full_port_complete=False))
print(json.dumps({name:digest(P/name)for name in('review.json','manifest.json','freeze.json')},sort_keys=True))
