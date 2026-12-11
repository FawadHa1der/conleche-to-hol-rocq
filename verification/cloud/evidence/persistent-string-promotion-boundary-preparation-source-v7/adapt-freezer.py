"""Prepare the inert retry source freezer; do not invoke it."""
import ast
import hashlib
import json
from pathlib import Path
import re

R = Path('/workspace/conleche-to-hol-rocq')
E = R / 'verification/cloud/evidence'
OLD = E / 'persistent-string-promotion-boundary-preparation-source-v6'
H = E / 'persistent-string-promotion-boundary-preparation-source-v7'
raw = (OLD / 'freeze-source.py').read_bytes()
assert hashlib.sha256(raw).hexdigest() == '212d52664e7d7218f81d9987a94baf7a39765467f10026314c17418bf718a083'
source = raw.decode()
replacements = {
    "OLD = E / 'persistent-string-promotion-boundary-preparation-source-v5'": "OLD = E / 'persistent-string-promotion-boundary-preparation-source-v6'",
    'persistent-string-promotion-boundary-preparation-source-v6': 'persistent-string-promotion-boundary-preparation-source-v7',
    'persistent-string-promotion-boundary-preparation-source-candidate-v6.json': 'persistent-string-promotion-boundary-preparation-source-candidate-v7.json',
    'persistent_string_promotion_boundary_preparation_source_manifest_v6': 'persistent_string_promotion_boundary_preparation_source_manifest_v7',
    'persistent_string_promotion_boundary_preparation_source_freeze_v6': 'persistent_string_promotion_boundary_preparation_source_freeze_v7',
    'persistent_string_promotion_boundary_preparation_source_candidate_v6': 'persistent_string_promotion_boundary_preparation_source_candidate_v7',
    "len(conservation['changed_assignments']) == 13": "len(conservation['changed_assignments']) == 8",
    "acceptance_conservation['literal_replacement_count'] == 27": "acceptance_conservation['literal_replacement_count'] == 21",
    "capture_tests['total'] == 51": "capture_tests['total'] == 52",
    "capture_tests['refusal'] == 41": "capture_tests['refusal'] == 42",
    "'thirteen_assignments_changed'": "'eight_assignments_changed'",
    "'acceptance_twenty_seven_literal_changes_only'": "'acceptance_twenty_one_literal_changes_only'",
    "'capture_source_fictional_checks': 51": "'capture_source_fictional_checks': 52",
}
pattern = re.compile('|'.join(re.escape(key) for key in sorted(replacements, key=len, reverse=True)))
seen = set()
def substitute(match):
    seen.add(match.group())
    return replacements[match.group()]
source = pattern.sub(substitute, source)
assert seen == set(replacements)
tree = ast.parse(source)
main = next(node for node in tree.body if isinstance(node, ast.FunctionDef) and node.name == 'main')
names = next(node for node in main.body if isinstance(node, ast.Assign) and len(node.targets) == 1
             and isinstance(node.targets[0], ast.Name) and node.targets[0].id == 'names')
new_names = (
    'CONTRACT.md', 'build-v7.py', 'test-generator.py', 'freeze-source.py',
    'adapt-generator.py', 'generator-derivation.json', 'generator-adaptation-dispatch.json',
    'adapt-freezer.py', 'freezer-derivation.json', 'freezer-adaptation-dispatch.json',
    'PARAMETERS.pending.json', 'generator-fictional-results.json', 'generator-fictional-dispatch.json',
    'generation-dispatch.json',
    'acceptance/CONTRACT.md', 'acceptance/build-acceptance.py', 'acceptance/test-source.py',
    'acceptance/PARAMETERS.pending.json', 'acceptance/contract-derivation.json', 'acceptance/contract-tool-return.json',
    'acceptance/derive-scaffold.py', 'acceptance/scaffold-derivation.json', 'acceptance/scaffold-tool-return.json',
    'acceptance/source-test-results.json', 'acceptance/source-tests-tool-return.json',
    'acceptance/generation-dispatch.json',
)
lines = source.splitlines(keepends=True)
first = sum(len(line) for line in lines[:names.lineno - 1]) + names.col_offset
last = sum(len(line) for line in lines[:names.end_lineno - 1]) + names.end_col_offset
source = source[:first] + 'names = ' + repr(new_names) + source[last:]
ast.parse(source)
target_raw = source.encode()
with (H / 'freeze-source.py').open('xb') as stream:
    stream.write(target_raw)
record = {
    'schema': 'persistent_string_promotion_capture_v7_freezer_derivation_v1',
    'baseline': {'path': str(OLD / 'freeze-source.py'), 'sha256': hashlib.sha256(raw).hexdigest()},
    'source': {'path': str(H / 'freeze-source.py'), 'sha256': hashlib.sha256(target_raw).hexdigest()},
    'literal_updates': replacements, 'owned_source_control_files': list(new_names),
    'freezer_invoked': False, 'source_packet_frozen': False,
    'actual_prepare_capture_or_acceptance_executed': False, 'proof_acceptance': False, 'full_port_complete': False,
}
with (H / 'freezer-derivation.json').open('xb') as stream:
    stream.write((json.dumps(record, indent=2, sort_keys=True) + '\n').encode())
print(json.dumps({'source': record['source'], 'freezer_invoked': False}, sort_keys=True))
