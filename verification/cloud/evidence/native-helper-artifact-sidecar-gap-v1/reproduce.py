"""Pure V1 diagnostic: legitimate missing-sidecar freshness is rejected."""
import sys
sys.dont_write_bytecode = True
import hashlib
import importlib.util
import json
from pathlib import Path
from unittest import mock

cloud = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
source = cloud / 'native_helper_artifact_contract_v1.py'
expected = '30b4c9c2b86e1991a2f5328d7200aa133debde9a0bcc3da6bc0eedb515860f69'
if hashlib.sha256(source.read_bytes()).hexdigest() != expected:
    raise RuntimeError('frozen V1 changed')
spec = importlib.util.spec_from_file_location('v1_isolated_fixture', cloud / 'test_native_helper_artifact_contract_v1.py')
tests = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = tests
spec.loader.exec_module(tests)
guards = []
try:
    for target in ['subprocess.Popen', 'subprocess.run', 'os.system', 'os.fork', 'fcntl.flock', 'builtins.open', 'os.open', 'os.stat', 'os.lstat', 'os.scandir', 'os.walk']:
        guard = mock.patch(target, side_effect=AssertionError('real operation forbidden'))
        guard.start()
        guards.append(guard)
    catalog, model, _, complete, _, payloads = tests.fixture()
    baseline = tests.c.validate_transition(catalog, model, 'freshness', complete, complete, payloads, payloads)
    sidecar = next(path for path, spec in model['artifacts'].items() if spec.kind == 'hash')
    before = dict(complete)
    before.pop(sidecar)
    before_payloads = dict(payloads)
    before_payloads.pop(sidecar)
    try:
        tests.c.validate_transition(catalog, model, 'freshness', before, complete, before_payloads, payloads)
    except tests.c.ContractError as error:
        failure = str(error)
    else:
        raise RuntimeError('expected V1 gap did not reproduce')
    print(json.dumps({'frozen_contract_sha256': expected, 'complete_baseline_pure_valid': baseline['pure_transition_valid'], 'only_missing_before_file': sidecar, 'target_artifact_present': model['artifacts'][sidecar].target in before, 'after_sidecar_recomputed_correctly': payloads[sidecar] == tests.c.lake_hash(payloads[model['artifacts'][sidecar].target]).encode(), 'missing_sidecar_creation_rejected': True, 'error': failure, 'actual_runtime_operations': False, 'full_port_complete': False}, indent=2, sort_keys=True))
finally:
    for guard in reversed(guards):
        guard.stop()
