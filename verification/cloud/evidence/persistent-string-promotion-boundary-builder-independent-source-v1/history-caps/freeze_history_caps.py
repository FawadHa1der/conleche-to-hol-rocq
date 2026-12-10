"""Freeze this narrow source review; read only named sources and owned evidence."""
from pathlib import Path
import hashlib
import json

R=Path('/workspace/conleche-to-hol-rocq')
E=R/'verification/cloud/evidence'
P=E/'persistent-string-promotion-boundary-builder-independent-source-v1/history-caps'
def h(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save(path,value):
    with path.open('x') as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')
names=[
 'persistent-string-promotion-boundary-builder-source-v1/materialize_boundary.py',
 'persistent-string-promotion-recovery-gate-source-v8/recovery_operational_v8.py',
 'launch-persistent-string-promotion-actual-v6.py',
 'run-persistent-string-promotion-guard-v8.py',
 'persistent-string-promotion-boundary-builder-source-v1/test_memory_and_parts.py',
 'persistent-string-promotion-boundary-builder-source-v1/test_issuance.py',
 'hol-remaining100-success-preservation-outer-source-v2/launcher.py',
 'hol-remaining100-success-portable-outer-source-v1/launcher.py']
pins={str(E/name):h(E/name) for name in names}
result=json.loads((P/'attempt02-stdout.json').read_text())
assert result['all_passed'] is True and result['check_count']==41
assert pins[str(E/names[0])]=='917a3aa73b133d580765bf58b9c7577ae9d7e403cb9e6849b9541cfc9b353bff'
save(P/'review.json',dict(schema='persistent_string_promotion_boundary_builder_independent_history_caps_review_v1',
 reviewer='v8_materializer_peer/history_caps',scope='source-only narrow memory/history/gate composition',
 source_review_passed_within_scope=True,blocking_findings=[],source_pins=pins,
 independent_check_count=41,acceptance_cases=15,refusal_cases=26,
 production_predicate_spies_used=False,source_attempts=2,failed_source_attempts_preserved=True,
 test_failure_reason='attempt01 expected-error substring was narrower than correct earlier refusal; attempt02 changes only that expected substring',
 actual_boundary_validated=False,operational_metadata_or_payload_read=False,
 physical_identity_observed=False,actual_absence_observed=False,
 execution_authorization=False,compiler_launch_authorized=False,proof_acceptance=False,full_port_complete=False))
files={str(p):dict(bytes=p.stat().st_size,sha256=h(p)) for p in sorted(P.iterdir()) if p.is_file() and p.name not in ('manifest.json','freeze.json')}
save(P/'manifest.json',dict(schema='persistent_string_promotion_boundary_builder_independent_history_caps_manifest_v1',files=files,source_pins=pins,
 actual_boundary_validated=False,execution_authorization=False,proof_acceptance=False,full_port_complete=False))
save(P/'freeze.json',dict(schema='persistent_string_promotion_boundary_builder_independent_history_caps_freeze_v1',
 manifest=dict(path=str(P/'manifest.json'),sha256=h(P/'manifest.json')),review=dict(path=str(P/'review.json'),sha256=h(P/'review.json')),
 file_count=len(files),independent_check_count=41,source_only=True,
 actual_boundary_validated=False,execution_authorization=False,proof_acceptance=False,full_port_complete=False))
print(json.dumps({name:h(P/name) for name in ('review.json','manifest.json','freeze.json')},sort_keys=True))
