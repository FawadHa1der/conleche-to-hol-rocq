"""Additive source-only retry binding for inert boundary launch companions."""
import ast
import hashlib
import json
from pathlib import Path

R = Path('/workspace/conleche-to-hol-rocq')
OLD = R / 'verification/cloud/evidence/persistent-string-promotion-final-boundary-review-root-launch-source-v6'
H = OLD / 'retry-v2'


def read(name, expected):
    raw = (OLD / name).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == expected
    return raw.decode()


def save(name, value):
    raw = value if type(value) is bytes else (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()
    with (H / name).open('xb') as stream:
        stream.write(raw)
    return {'path': str(H / name), 'sha256': hashlib.sha256(raw).hexdigest()}


original = read('build-companions.py', 'e8c359ac2056c05cd51d93bca5d310e2a66844b2b7bdb0b2ff387b8ad9821267')
source = original
changes = {
    "H = E / 'persistent-string-promotion-final-boundary-review-root-launch-source-v6'": "H = E / 'persistent-string-promotion-final-boundary-review-root-launch-source-v6/retry-v2'",
    "'6dda92aceb32de000ba451828f85c5744c78afa5d6139f29a8d7d01ac59617ad', None)": "'6dda92aceb32de000ba451828f85c5744c78afa5d6139f29a8d7d01ac59617ad', E / 'persistent-string-promotion-boundary-selection-v8-draft/boundary-bindings.draft.json')",
    "C / 'persistent-string-promotion-boundary-preparation-root-source-review-v6.json'": "C / 'persistent-string-promotion-boundary-preparation-root-source-review-v7.json'",
    "'persistent-string-promotion-boundary-preparation-root-launch-v6': 'persistent-string-promotion-boundary-preparation-root-launch-v7'": "'persistent-string-promotion-boundary-preparation-root-launch-v6': 'persistent-string-promotion-boundary-preparation-root-launch-v8'",
}
for old, new in changes.items():
    assert source.count(old) == 1, old
    source = source.replace(old, new)
ast.parse(source)
source_ref = save('build-companions.py', source.encode())
tests = read('test-companions.py', 'fdb32c23fef554400891b96da2872105af4b73d889b92944c909765a259add75')
tests = tests.replace("root-launch-source-v6')", "root-launch-source-v6/retry-v2')")
ast.parse(tests)
tests_ref = save('test-companions.py', tests.encode())
parameters = json.loads(read('PARAMETERS.pending.json', 'cd7b16c7b88aafbdc8b095a6cc5462e99bb3b4f901bfd810f60c32cb89de7fa4'))
parameters['descriptors']['binding']['path'] = str(R / 'verification/cloud/evidence/persistent-string-promotion-boundary-selection-v8-draft/boundary-bindings.draft.json')
parameters['descriptors']['capture_source_root_review']['path'] = str(R / 'verification/cloud/persistent-string-promotion-boundary-preparation-root-source-review-v7.json')
parameters_ref = save('PARAMETERS.pending.json', parameters)
def functions(text):
    return {node.name: ast.dump(node, include_attributes=False) for node in ast.parse(text).body if isinstance(node, ast.FunctionDef)}
before, after = functions(original), functions(source)
assert set(before) == set(after)
assert [name for name in before if before[name] != after[name]] == ['replacements']
save('derivation.json', {
    'schema': 'persistent_string_promotion_boundary_root_launch_v6_retry_source_derivation_v1',
    'baseline_generator': {'path': str(OLD / 'build-companions.py'), 'sha256': 'e8c359ac2056c05cd51d93bca5d310e2a66844b2b7bdb0b2ff387b8ad9821267'},
    'generator': source_ref, 'tests': tests_ref, 'parameters': parameters_ref,
    'exact_generator_literal_replacements': changes,
    'only_changed_generator_function': 'replacements',
    'original_issue_and_confirm_functions_unchanged': True,
    'driver_V4_and_root_review_V4_unchanged': True,
    'bindings_V6_and_actual_acceptance_V6_unchanged': True,
    'actual_capture_scan_capsule_or_confirmation_executed': False,
    'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False,
})
print(json.dumps({'generator': source_ref, 'tests': tests_ref, 'parameters': parameters_ref}, sort_keys=True))
