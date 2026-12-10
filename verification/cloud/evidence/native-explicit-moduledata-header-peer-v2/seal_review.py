"""Seal bounded retained source/model review only; no external observations."""
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CLOUD = ROOT / 'verification/cloud'
AUTHOR = CLOUD / 'evidence/native-explicit-moduledata-header-source-v2'

def pin(path):
    raw = path.read_bytes()
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}

author_manifest = json.loads((AUTHOR / 'manifest.json').read_text())
for path, expected in author_manifest['files'].items():
    assert pin(ROOT / path) == expected, path
author = json.loads((AUTHOR / 'model-checks-attempt01.json').read_text())
reproduced = json.loads((HERE / 'model-checks-reproduction01.json').read_text())
for key in ('checks', 'check_count', 'source_sha256', 'provider_validator_sha256', 'lean_theorem_declarations'):
    assert reproduced[key] == author[key], key
independent = json.loads((HERE / 'independent-checks.json').read_text())
assert author['check_count'] == reproduced['check_count'] == 45
assert independent['check_count'] == 39
assert pin(AUTHOR / 'ModuleDataHeader.lean') == pin(HERE / 'ModuleDataHeader.lean')
assert pin(AUTHOR / 'check_model.py') == pin(HERE / 'check_model.py')

report = {
    'schema': 'native_explicit_moduledata_header_independent_source_review_v2',
    'result': 'no_new_source_blocker_identified',
    'source': pin(AUTHOR / 'ModuleDataHeader.lean'),
    'author_manifest': pin(AUTHOR / 'manifest.json'),
    'author_freeze': pin(AUTHOR / 'source-freeze.json'),
    'author_pins_checked': len(author_manifest['files']),
    'author_bytes_checked': sum(p['bytes'] for p in author_manifest['files'].values()),
    'resolved_finding': 'V1 enclosing ConLeche.Name shadowing is removed by root-qualified Lean endpoint types.',
    'source_conservation': 'After comments, root qualifications, and open Lean removal, all algorithms and twenty theorem declarations are unchanged.',
    'author_checks_reproduced': 45,
    'independent_checks': 39,
    'reproduction_tool_chunk': 'b08514',
    'reproduction_exit_code': 0,
    'independent_tool_chunk': '12b183',
    'independent_exit_code': 0,
    'reproduction_method': 'Exact frozen checker/source copied unchanged to this unique independent folder. The checker reads only pinned retained provider source and writes only its local fictional-model result.',
    'failure_history': 'No new test failure. Original V1 namespace defect, V1 source scanner failure, and author V2 first-freeze helper failure remain preserved and pinned.',
    'limitations': [
        'Finite source reasoning and Python model agreement are not Lean elaboration or kernel proof checks.',
        'There is no formal JSON injectivity, serialization, or cross-language correspondence theorem.',
        'ModuleData can be caller-constructed; typed projection authenticates no actual decoder/file/provider.',
        'The twenty proof statements preserve header fields only, not other ModuleData payload.',
        'Actual original byte/region/lifetime binding, runtime correctness, compiler/provider authentication and resource admission remain open.',
        'Root source clearance is a distinct decision.'
    ],
    'source_candidate_ready': False,
    'elaboration_tested': False,
    'json_correctness_formally_proved': False,
    'actual_provider_authenticated': False,
    'native_correspondence_complete': False,
    'proof_complete': False,
    'full_port_complete': False,
}
with (HERE / 'review.json').open('x') as out:
    json.dump(report, out, indent=2, sort_keys=True); out.write('\n')
paths = {ROOT / path for path in author_manifest['files']}
paths.update({AUTHOR / 'manifest.json', AUTHOR / 'source-freeze.json',
              CLOUD / 'evidence/native-explicit-moduledata-header-source-v2-freeze-tool-collection.json'})
paths.update(p for p in HERE.iterdir() if p.is_file())
manifest = {'schema': 'native_explicit_moduledata_header_independent_manifest_v2',
            'files': {str(p.relative_to(ROOT)): pin(p) for p in sorted(paths)}}
with (HERE / 'manifest.json').open('x') as out:
    json.dump(manifest, out, indent=2, sort_keys=True); out.write('\n')
freeze = {'schema': 'native_explicit_moduledata_header_independent_freeze_v2',
          'manifest': pin(HERE / 'manifest.json'), 'review': pin(HERE / 'review.json'),
          'checked_files': len(manifest['files']),
          'checked_bytes': sum(x['bytes'] for x in manifest['files'].values()),
          'source_candidate_ready': False, 'elaboration_tested': False,
          'actual_provider_authenticated': False, 'proof_complete': False,
          'full_port_complete': False}
with (HERE / 'freeze.json').open('x') as out:
    json.dump(freeze, out, indent=2, sort_keys=True); out.write('\n')
print(json.dumps({'review': pin(HERE / 'review.json'), 'manifest': pin(HERE / 'manifest.json'),
                  'freeze': pin(HERE / 'freeze.json'), 'checked_files': freeze['checked_files'],
                  'checked_bytes': freeze['checked_bytes'], 'full_port_complete': False}, sort_keys=True))
