"""Pin finite source/model evidence; never invoke Lean or observe artifacts."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json

H = Path(__file__).resolve().parent
ROOT = H.parents[3]
C = ROOT / 'verification/cloud'

def digest(path):
    raw = path.read_bytes()
    return {'sha256': hashlib.sha256(raw).hexdigest(), 'bytes': len(raw)}

peer = json.loads((C / 'evidence/native-explicit-moduledata-header-peer-v1/review.json').read_text())
paths = {entry['path'] for entry in peer['pins']}
for entry in peer['pins']:
    assert digest(ROOT / entry['path']) == {k: entry[k] for k in ('sha256', 'bytes')}
paths.update(str(p.relative_to(ROOT)) for p in H.iterdir() if p.is_file())
for directory in ('native-explicit-moduledata-header-source-v1', 'native-explicit-moduledata-header-peer-v1'):
    paths.update(str(p.relative_to(ROOT)) for p in (C / 'evidence' / directory).iterdir() if p.is_file())
for relative in (
    'evidence/native-explicit-e7-provider-plan-source-v2/CONTRACT.md',
    'evidence/native-explicit-e7-provider-plan-source-v2/SUPPLIER_DESIGN.md',
    'native-explicit-e7-provider-plan-root-source-review-v2.json',
    'evidence/native-explicit-theorem-codec-source-v1/StructuralJson.lean',
    'evidence/native-explicit-theorem-emitter-bindings-source-v1/EmitterBindings.lean',
):
    paths.add(str((C / relative).relative_to(ROOT)))
pins = {p: digest(ROOT / p) for p in sorted(paths)}
model = json.loads((H / 'model-checks-attempt01.json').read_text())
source = digest(H / 'ModuleDataHeader.lean')
assert source['sha256'] == model['source_sha256'] == 'a04e9c9b516c7064838f7200a739bc2dc8927fe7d83eb77cbec7145378215b8b'
assert model['check_count'] == 45 and len(model['lean_theorem_declarations']) == 20
assert model['lean_theorems_checked'] is False and model['full_port_complete'] is False
manifest = {'schema': 'native_explicit_moduledata_header_source_manifest_v2', 'files': pins}
with (H / 'manifest.json').open('x') as out:
    json.dump(manifest, out, sort_keys=True, indent=2)
    out.write('\n')
record = {
    'schema': 'native_explicit_moduledata_header_source_freeze_v2',
    'recorded_utc': datetime.now(timezone.utc).isoformat(),
    'manifest': digest(H / 'manifest.json'),
    'source': source,
    'checked_files': len(pins),
    'checked_bytes': sum(p['bytes'] for p in pins.values()),
    'author_checks': 45,
    'uncompiled_lean_theorem_declarations': model['lean_theorem_declarations'],
    'scope': 'Finite immutable source and model-check packet; no actual decoder, compiler, process, native or proof observation',
    'source_candidate_ready': False,
    'independent_successor_review_complete': False,
    'elaboration_tested': False,
    'json_correctness_formally_proved': False,
    'actual_provider_authenticated': False,
    'native_correspondence_complete': False,
    'proof_complete': False,
    'full_port_complete': False,
}
with (H / 'source-freeze.json').open('x') as out:
    json.dump(record, out, sort_keys=True, indent=2)
    out.write('\n')
print(json.dumps({'checked_files': len(pins), 'checked_bytes': record['checked_bytes'], 'source_sha256': source['sha256'], 'manifest_sha256': digest(H / 'manifest.json')['sha256'], 'freeze_sha256': digest(H / 'source-freeze.json')['sha256'], 'source_candidate_ready': False, 'full_port_complete': False}, sort_keys=True))
