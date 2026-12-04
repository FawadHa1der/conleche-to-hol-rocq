#!/usr/bin/env python3
"""Repository-only AST delta and pin audit; no candidate import or proof jobs."""
import ast
import hashlib
import json
from pathlib import Path
import re

ROOT = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
OUT = ROOT / 'evidence/failed-main-prefix-v4-independent-source'
PINS = {
    'rocq_failed_main_prefix_common_v3.py': 'f25b01ef11fd2512b8c3d0295a6ed765f63ad65c81d3f15987a9bf91b1b17e79',
    'rocq_failed_main_prefix_v3.py': 'e366955caf431a3edc988dfeec8b02f7290b7dce6c52697f11294deac472f5ae',
    'review_rocq_failed_main_prefix_v3.py': 'a59f36b262d0b9f249a20c3c1c3db6fddee844d8b12ce19e9a1404c89dfb3551',
    'rocq_failed_main_prefix_common_v4.py': 'e29444b642f49d15ecfc71e6d59ec28da6a77dad09b7bffb362c5f870d8d0b71',
    'rocq_failed_main_prefix_v4.py': '376c8d0a735f6815c970611c8229c7d079b71dad87c886d8de5cd5815c4275c6',
    'review_rocq_failed_main_prefix_v4.py': '0cca100b6a3024c0d3a690ed29bef17153d831fa39f036208052cf578186cea2',
    'rocq_extend.py': 'd68c6f2a844f83e35fccb12ae2877a0035f6c9ec4de7c3344fe8f9a3676b5aaa',
    'rocq_fresh.py': 'b640fdbc3a6027ef85de1561dd918f8cf225321e6c39f4fd38bc48d046ce826f',
    'linux_job.py': 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6',
}
raw = {name: (ROOT / name).read_bytes() for name in PINS}
for name, digest in PINS.items():
    assert hashlib.sha256(raw[name]).hexdigest() == digest, name
renames = {
    'rocq_failed_main_prefix_common_v3': 'rocq_failed_main_prefix_common_v4',
    'rocq_failed_main_prefix_v3': 'rocq_failed_main_prefix_v4',
    'review_rocq_failed_main_prefix_v3': 'review_rocq_failed_main_prefix_v4',
    PINS['rocq_failed_main_prefix_common_v3.py']: PINS['rocq_failed_main_prefix_common_v4.py'],
    PINS['rocq_failed_main_prefix_v3.py']: PINS['rocq_failed_main_prefix_v4.py'],
}
reports = []
for stem, allowed in [
    ('rocq_failed_main_prefix_common', ['verify_commands']),
    ('rocq_failed_main_prefix', ['execute']),
    ('review_rocq_failed_main_prefix', ['verify_completed']),
]:
    old = raw[stem + '_v3.py'].decode()
    for before, after in renames.items():
        old = old.replace(before, after)
    old = re.sub(r'(rocq_failed_main_prefix_[A-Za-z_]+)_v3', r'\1_v4', old)
    old_ast, new_ast = ast.parse(old), ast.parse(raw[stem + '_v4.py'].decode())
    def definitions(tree):
        return {node.name: ast.dump(node, include_attributes=False) for node in tree.body
                if isinstance(node, (ast.FunctionDef, ast.ClassDef))}
    def other(tree):
        return [ast.dump(node, include_attributes=False) for node in tree.body
                if not isinstance(node, (ast.FunctionDef, ast.ClassDef))]
    previous, current = definitions(old_ast), definitions(new_ast)
    assert set(previous) == set(current)
    changed = [name for name in previous if previous[name] != current[name]]
    assert changed == allowed, (stem, changed)
    assert other(old_ast) == other(new_ast)
    reports.append({'source': stem + '_v4.py', 'changed_definitions_after_identity_normalization': changed,
                    'unchanged_definitions': [name for name in previous if name not in changed],
                    'other_module_statements_unchanged_after_identity_normalization': True})

# All identity-critical source guards must bind exact new source hashes.
assert PINS['rocq_failed_main_prefix_common_v4.py'].encode() in raw['rocq_failed_main_prefix_v4.py']
assert PINS['rocq_failed_main_prefix_common_v4.py'].encode() in raw['review_rocq_failed_main_prefix_v4.py']
assert PINS['rocq_failed_main_prefix_v4.py'].encode() in raw['review_rocq_failed_main_prefix_v4.py']
assert b"ORIGIN_SCHEMA = 'rocq_failed_main_prefix_origin_v2'" in raw['rocq_failed_main_prefix_common_v4.py']
assert b"'coqdep_sort_order': None" in raw['rocq_failed_main_prefix_v4.py']
assert b"common.exact(result['coqdep_sort_order'], summary['coqdep_sort_order'], 'actual new sort replay')" in raw['rocq_failed_main_prefix_v4.py']
assert b"'coqdep_sort_order': summary['coqdep_sort_order']" in raw['review_rocq_failed_main_prefix_v4.py']
assert b"common.exact(common.verify_commands(after, request_sha, preflight_sha, result['commands'], audit), summary" in raw['review_rocq_failed_main_prefix_v4.py']
for name, data in raw.items():
    assert (ROOT / name).read_bytes() == data
OUT.mkdir(exist_ok=False)
snapshots = {}
for name, data in raw.items():
    with (OUT / name).open('xb') as stream:
        stream.write(data)
    snapshots[str(OUT / name)] = PINS[name]
report = {'schema': 'failed_main_prefix_v4_independent_static_delta_v1',
          'checked_files': {str(ROOT / name): digest for name, digest in PINS.items()},
          'snapshots': snapshots, 'ast_comparisons': reports,
          'identity_normalization': renames,
          'schema_normalization_regex': r'(rocq_failed_main_prefix_[A-Za-z_]+)_v3 -> \1_v4',
          'origin_schema_v2_unchanged': True, 'status': 'static_delta_passed',
          'actual_proof_jobs': 0, 'proof_acceptance': False,
          'usable_as_origin': False, 'full_port_complete': False}
with (OUT / 'static-report.json').open('x') as stream:
    json.dump(report, stream, sort_keys=True, indent=2)
    stream.write('\n')
print(json.dumps({'status': report['status'], 'report': str(OUT / 'static-report.json'),
    'report_sha256': hashlib.sha256((OUT / 'static-report.json').read_bytes()).hexdigest(),
    'checked_files': len(PINS), 'unchanged_definitions': sum(len(row['unchanged_definitions']) for row in reports)}))
