"""Finite source packet authentication and serial source-only reproduction."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path('/workspace/conleche-to-hol-rocq')
SOURCE = ROOT / 'verification/cloud/evidence/persistent-string-promotion-boundary-builder-source-v1'
HERE = Path(__file__).resolve().parent
PINS = {
    SOURCE / 'manifest.json': '6fd8c96ea32681b66e71eedb5ba0a15ffd9e4bc8300d6b473d155bd0a8c35d9a',
    SOURCE / 'freeze.json': '5b26e70b15e836dccf90881a3f578f83c40a71d09dd5c0b785a88aba5d28bd0b',
    SOURCE / 'materialize_boundary.py': '917a3aa73b133d580765bf58b9c7577ae9d7e403cb9e6849b9541cfc9b353bff',
    ROOT / 'verification/cloud/persistent-string-promotion-boundary-builder-source-candidate-v1.json': '3765d07624f9fdd4941ea761323d2cc93139640d9090f19abdda0a381b306814',
}

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def checked(path, expected):
    path = Path(path)
    raw = path.read_bytes()
    assert sha(raw) == expected, str(path)
    return raw

for path, expected in PINS.items():
    checked(path, expected)
manifest = json.loads(checked(SOURCE/'manifest.json', PINS[SOURCE/'manifest.json']))
for path, value in manifest['files'].items():
    path = SOURCE/path
    if type(value) is dict:
        raw = checked(path, value['sha256'])
        assert len(raw) == value['bytes']
    else:
        checked(path, value)
for path, expected in manifest['source_dependencies'].items():
    checked(path, expected)
refs = json.loads((SOURCE/'independent-source-evidence-refs.json').read_bytes())
for path, value in refs['files'].items():
    assert len(checked(path, value['sha256'])) == value['bytes']

# The sole additional fixture dependency is an explicitly pinned source template.
extra = ROOT/'verification/cloud/evidence/hol-remaining100-success-preservation-outer-source-v2/outer-command-template.json'
checked(extra, '4c7231499bfc9c9941fa8b5cddc677b981e740f16e543375ab26f7e2ac96bace')
out = HERE/'author-reproduction-attempt01'
out.mkdir()
rows = []
for name in ['test_memory_and_parts.py', 'test_issuance.py', 'test_portable_reports.py', 'test_portable_outer.py']:
    argv = [sys.executable, '-I', '-B', str(SOURCE/name)]
    result = subprocess.run(argv, capture_output=True)
    for suffix, raw in [('stdout', result.stdout), ('stderr', result.stderr)]:
        (out/(name+'.'+suffix)).write_bytes(raw)
    row = {'argv': argv, 'exit_code': result.returncode,
           'stdout_sha256': sha(result.stdout), 'stderr_sha256': sha(result.stderr)}
    if result.returncode == 0:
        report = json.loads(result.stdout)
        row.update(check_count=report['check_count'], all_passed=report['all_passed'],
                   byte_identical_to_author_attempt05=result.stdout == (SOURCE/'attempt05'/(name+'.stdout')).read_bytes())
    rows.append(row)
report = {'schema': 'persistent_string_promotion_boundary_independent_source_reproduction_v1',
          'author_packet_files': len(manifest['files']), 'source_dependencies': len(manifest['source_dependencies']),
          'prior_independent_source_files': len(refs['files']), 'additional_source_template': str(extra),
          'results': rows, 'all_passed': all(r['exit_code'] == 0 and r.get('all_passed') is True and r.get('byte_identical_to_author_attempt05') is True for r in rows),
          'source_only': True, 'operational_inputs_read': False, 'proof_acceptance': False, 'full_port_complete': False}
(out/'report.json').write_text(json.dumps(report, indent=2, sort_keys=True)+'\n')
print(json.dumps({k: report[k] for k in ('author_packet_files','source_dependencies','prior_independent_source_files','all_passed')}, sort_keys=True))
print(json.dumps({'counts': [r.get('check_count') for r in rows], 'source_only': True, 'full_port_complete': False}, sort_keys=True))
raise SystemExit(0 if report['all_passed'] else 1)
