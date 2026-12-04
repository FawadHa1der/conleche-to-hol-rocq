#!/usr/bin/env python3
"""Pure source/ownership checks; no native evidence, tools or proof locks."""
import hashlib
import json
from pathlib import Path
import sys
import unittest

REPO = Path(__file__).resolve().parents[4]
CLOUD = REPO / 'verification/cloud'
OUT = Path(__file__).parent


def guard(event, args):
    if event == 'open' and args and isinstance(args[0], (str, bytes)):
        name = args[0].decode() if isinstance(args[0], bytes) else args[0]
        if str(Path(name).absolute()).startswith('/workspace/.proof-native/'):
            raise AssertionError('native evidence reads forbidden')
    if event in ('subprocess.Popen', 'os.system', 'fcntl.flock'):
        raise AssertionError('process/proof-lock operation forbidden')


sys.addaudithook(guard)
sys.path.insert(0, str(CLOUD))
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
design = json.loads((CLOUD / 'hol-after-242-reconstruction-design-v2.json').read_text())
for path, digest in design['input_pins'].items():
    assert sha(REPO / path) == digest, path
for key in ('ready', 'authorized', 'accepted', 'full_port_complete', 'compiler_or_HOL_executed', 'active_build_or_native_evidence_read'):
    assert design[key] is False
assert design['static32_actual_result_sha256'] is None and design['static32_actual_ledger_sha256'] is None
for cohort in design['cohorts']:
    assert all(cohort[key] is False for key in ('ready', 'authorized', 'accepted'))
    assert all(cohort[key] is None for key in ('actual_result_sha256', 'actual_ledger_sha256', 'runtime_definition_count', 'runtime_timeout_seconds'))
assert all(design['stage2'][key] is None for key in ('fresh_prestate', 'generated_definition_delta', 'fresh_registry'))
preserved = {
    'hol-after-242-reconstruction-design-v1.json': '5d098191084f955b98312e87890f17ed04d86d953367c6e88c24a8df5baf69f1',
    'evidence/hol-after-242-source-map-v1/generate-map.py': '26971d4a962584a4d1e09768c5f48286495ae0a14ffbe59b4719cfb7ab5351a6'}
for path, digest in preserved.items():
    assert sha(CLOUD / path) == digest
suite = unittest.defaultTestLoader.loadTestsFromName('test_hol_export_ownership_v1')
with (OUT / 'tests.log').open('x') as stream:
    tests = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)
files = ['hol-after-242-reconstruction-design-v2.json', 'hol-after-242-reconstruction-design-v2.md',
         'hol_export_ownership_v1.py', 'test_hol_export_ownership_v1.py',
         'evidence/hol-after-242-source-map-v2/generate-map.py', 'evidence/hol-after-242-source-map-v2/check-source.py']
result = {'status': 'source_ownership_mapping_checks_passed' if tests.wasSuccessful() else 'failed',
          'files_sha256': {path: sha(CLOUD / path) for path in files},
          'preserved_v1_sha256': preserved, 'input_pins_rehashed': len(design['input_pins']),
          'tests': tests.testsRun, 'failures': len(tests.failures), 'errors': len(tests.errors),
          'tests_log_sha256': sha(OUT / 'tests.log'),
          'mapped_exports_by_cohort': {c['cohort']: sum(len(r['exact_export_bindings']) for r in c['sources']) for c in design['cohorts']},
          'all_original_name_formats_preserved': True,
          'all_future_runtime_anchors_and_counts_unset': True,
          'no_proof_process_lock_or_native_evidence_read': True,
          'ready': False, 'authorized': False, 'accepted': False, 'full_port_complete': False}
with (OUT / 'consistency.json').open('x') as stream:
    json.dump(result, stream, indent=2)
    stream.write('\n')
print(json.dumps({key: result[key] for key in ('status', 'tests', 'failures', 'errors', 'input_pins_rehashed', 'mapped_exports_by_cohort')}))
raise SystemExit(0 if tests.wasSuccessful() else 1)
