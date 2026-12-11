"""Additive source-only retry derivation from frozen V6 generator and tests."""
import ast
import hashlib
import json
from pathlib import Path
import re

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
E = C / 'evidence'
OLD = E / 'persistent-string-promotion-boundary-preparation-source-v6'
H = E / 'persistent-string-promotion-boundary-preparation-source-v7'
ROOT_REVIEW_SHA = 'e36f17b3559704658800fb9a07eaa101414d656acbb7d10899180b2639f0f280'


def read(name, expected):
    raw = (OLD / name).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == expected
    return raw.decode()


def replace_all_once(text, values):
    pattern = re.compile('|'.join(re.escape(key) for key in sorted(values, key=len, reverse=True)))
    found = set()
    def replacement(match):
        found.add(match.group())
        return values[match.group()]
    result = pattern.sub(replacement, text)
    assert found == set(values), sorted(set(values) - found)
    return result


def save(name, raw):
    if type(raw) is not bytes:
        raw = (json.dumps(raw, indent=2, sort_keys=True) + '\n').encode()
    with (H / name).open('xb') as stream:
        stream.write(raw)
    return {'path': str(H / name), 'sha256': hashlib.sha256(raw).hexdigest()}


generator = read('build-v6.py', '7000b1843d5d9ca08110335c9215f0e1d3438d4928be6ecae90fca2201967694')
generator = replace_all_once(generator, {
    "OLD = E / 'persistent-string-promotion-boundary-preparation-source-v5'": "OLD = E / 'persistent-string-promotion-boundary-preparation-source-v6'",
    'persistent-string-promotion-boundary-preparation-source-v6': 'persistent-string-promotion-boundary-preparation-source-v7',
    'persistent-string-promotion-boundary-preparation-v7': 'persistent-string-promotion-boundary-preparation-v8',
    'persistent-string-promotion-boundary-preparation-root-disposition-v7.json': 'persistent-string-promotion-boundary-preparation-root-disposition-v8.json',
    'persistent-string-promotion-boundary-preparation-root-source-review-v6.json': 'persistent-string-promotion-boundary-preparation-root-source-review-v7.json',
    'persistent-string-promotion-boundary-preparation-root-launch-v7': 'persistent-string-promotion-boundary-preparation-root-launch-v8',
    'persistent-string-promotion-boundary-selection-v7-draft': 'persistent-string-promotion-boundary-selection-v8-draft',
    'persistent-string-promotion-boundary-selection-root-draft-review-v6.json': 'persistent-string-promotion-boundary-selection-root-draft-review-v7.json',
    'persistent-string-promotion-boundary-selection-independent-review-v7.json': 'persistent-string-promotion-boundary-selection-independent-review-v8.json',
    'persistent_string_promotion_boundary_selection_root_draft_review_v6': 'persistent_string_promotion_boundary_selection_root_draft_review_v7',
    'persistent_string_promotion_capture_v6_': 'persistent_string_promotion_capture_v7_',
    '17f8d48185a01286518361aea1582f75400b313fea87ccf208e636fa0143806e': 'cc76dc0d3001ae121c5b234a8a98c463fd3327b544cf8d77ce311a9c77cfdd00',
    '99354105f8c5216422f5dbc8c95a55bbf45d1979d5723307ee91babf3dd239a8': 'b40d35be08ab40643e65c0f2ceeff6b010d95d7405bd33e2cc7f05faca20c405',
    'c87cf7df0542399d51f02259cb80920dee9dd95839043c1a5b5c52a3303cc2c3': '2219fe4471586e6e3b49fc800ffecdcb2dd4efa71b16e298dbc2b3a3b6fe8171',
    '437f21504fd25679bbfaa22cd379483783585f8ca8ee218d14e290b46fd55ae3': '4b2e38361db2780c2da4c392b8dff86e5b20bac31dcfe28354ee85459b8abb46',
    "need(len(values) == 13, 'exact thirteen assignment changes')": "need(len(values) == 8, 'exact eight assignment changes')",
})
removed = []
lines = []
fixed = {'DEST', 'MATERIALIZER', 'MATERIALIZER_SHA', 'MATERIALIZER_REVIEW', 'MATERIALIZER_REVIEW_SHA'}
for line in generator.splitlines(keepends=True):
    match = re.match(r"        '([A-Z_]+)': ", line)
    if match and match.group(1) in fixed:
        removed.append(match.group(1))
    else:
        lines.append(line)
assert set(removed) == fixed and len(removed) == 5
generator = ''.join(lines)
marker = "    need(parameters['materializer']['sha256'] == MATERIALIZER_SHA, 'exact final MAT6 source')\n"
assert generator.count(marker) == 1
generator = generator.replace(marker, marker + "    need(parameters['materializer_root_review']['sha256'] == " + repr(ROOT_REVIEW_SHA) + ", 'unchanged exact MAT6 root review')\n")
ast.parse(generator)
generator_ref = save('build-v7.py', generator.encode())

tests = read('test-generator.py', 'c261990034cfa3e16ca4a0156bead267fa524576c7a23eae6d5dcdb0eaac4fb6')
tests = replace_all_once(tests, {
    'persistent-string-promotion-boundary-preparation-source-v6': 'persistent-string-promotion-boundary-preparation-source-v7',
    'build-v6.py': 'build-v7.py',
    'persistent_string_promotion_capture_v6_': 'persistent_string_promotion_capture_v7_',
    'persistent_string_promotion_boundary_selection_root_draft_review_v6': 'persistent_string_promotion_boundary_selection_root_draft_review_v7',
    'EXPECTED_FILES = 4406': 'EXPECTED_FILES = 7570',
    "len(conservation['changed_assignments']) == 13": "len(conservation['changed_assignments']) == 8",
    'changes only 13 assignments': 'changes only 8 assignments',
})
marker = "for key in ('binding', 'selection_root_review', 'materializer_root_review'):\n    parameters[key]['sha256'] = fixture_sha(key)"
assert tests.count(marker) == 1
tests = tests.replace(marker, "for key in ('binding', 'selection_root_review'):\n    parameters[key]['sha256'] = fixture_sha(key)")
marker = "check('complete fictional parameters validate in memory', True, lambda: g['validate_parameters'](parameters))\n"
assert tests.count(marker) == 1
tests = tests.replace(marker, marker + "wrong_fixed_review = copy.deepcopy(parameters)\nwrong_fixed_review['materializer_root_review']['sha256'] = fixture_sha('wrong-fixed-MAT6-review')\ncheck('unchanged MAT6 root review substitution refuses', False, lambda: g['validate_parameters'](wrong_fixed_review))\n")
ast.parse(tests)
tests_ref = save('test-generator.py', tests.encode())

parameters = json.loads((OLD / 'PARAMETERS.pending.json').read_bytes())
parameters['schema'] = 'persistent_string_promotion_capture_v7_source_parameters_v1'
parameters['binding'] = {'path': str(E / 'persistent-string-promotion-boundary-selection-v8-draft/boundary-bindings.draft.json'), 'sha256': None}
parameters['selection_root_review'] = {'path': str(C / 'persistent-string-promotion-boundary-selection-root-draft-review-v7.json'), 'sha256': None}
parameters['materializer_root_review']['sha256'] = ROOT_REVIEW_SHA
parameters_ref = save('PARAMETERS.pending.json', parameters)
save('generator-derivation.json', {
    'schema': 'persistent_string_promotion_capture_v7_generator_derivation_v1',
    'generator': generator_ref, 'tests': tests_ref, 'pending_parameters': parameters_ref,
    'exact_capture_baseline': {'path': str(OLD / 'prepare.py'), 'sha256': 'cc76dc0d3001ae121c5b234a8a98c463fd3327b544cf8d77ce311a9c77cfdd00'},
    'only_runtime_assignments_to_change': ['SELF', 'ATTEMPT', 'REQUEST', 'RUNNER_REVIEW', 'BINDING', 'BINDING_SHA', 'EXPECTED_FILES', 'EXPECTED_BYTES'],
    'unchanged_runtime_assignments': sorted(fixed), 'captured_payloads_read': False,
    'actual_capture_or_acceptance_executed': False, 'execution_authorization': False,
    'proof_acceptance': False, 'full_port_complete': False,
})
print(json.dumps({'generator': generator_ref, 'tests': tests_ref, 'parameters': parameters_ref}, sort_keys=True))
