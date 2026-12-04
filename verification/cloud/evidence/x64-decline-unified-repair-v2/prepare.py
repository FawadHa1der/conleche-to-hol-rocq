#!/usr/bin/env python3
"""Record the authorized tactic-only repair; no proof tools or locks."""
import copy
import datetime
import difflib
import hashlib
import importlib.util
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[4]
HERE = Path(__file__).resolve().parent
CLOUD = ROOT / 'verification/cloud'
TARGET = ROOT / 'rocq/X64DeclineUnified.v'
OLD_SHA = '53656916f17e86c9df199f59601cd27fd99650cf34c005e63a9a061ad2b336e9'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def sha(path):
    return digest(path.read_bytes())


def read(path):
    return json.loads(path.read_text())


def write(path, data):
    with path.open('x') as out:
        out.write(json.dumps(data, indent=2, sort_keys=True) + '\n')


before = (HERE / 'before-X64DeclineUnified.v').read_text()
after = TARGET.read_text()
assert digest(before.encode()) == OLD_SHA
old_destruct = 'destruct ReadOnlyInstruction; intro Next.'
new_destruct = 'destruct ReadOnlyInstruction as [r z|r t|cc target|]; intro Next.'
old_test = 'destruct (test condition (status d)); split;'
new_test = 'destruct (test cc (status d)); split;'
assert before.count(old_destruct) == before.count(old_test) == 1
assert after == before.replace(old_destruct, new_destruct).replace(old_test, new_test)
proof_pattern = re.compile(r'\bProof\.(.*?)\bQed\.', re.S)
old_proofs = proof_pattern.findall(before)
new_proofs = proof_pattern.findall(after)
assert len(old_proofs) == len(new_proofs) == 22
changed_proofs = [n for n, (a, b) in enumerate(zip(old_proofs, new_proofs), 1) if a != b]
assert changed_proofs == [14]
old_outside = proof_pattern.sub('Proof. <body omitted> Qed.', before)
new_outside = proof_pattern.sub('Proof. <body omitted> Qed.', after)
assert old_outside == new_outside
statement_pattern = re.compile(r'^(?:Lemma|Theorem)\s+(\w+)\b(.*?)\bProof\.', re.S | re.M)
old_statements = statement_pattern.findall(before)
assert old_statements == statement_pattern.findall(after)
assert len(old_statements) == 22
assert old_statements[13][0] == 'readonly_interp_frame'
assert not re.search(r'\b(?:Admitted|admit|Axiom|Axioms|Parameter|Parameters|Abort)\b', after)

before_manifest = read(HERE / 'before-manifest.json')
for name, row in before_manifest.items():
    assert sha(ROOT / row['snapshot']) == row['sha256']
    if name != 'rocq/X64DeclineUnified.v':
        assert sha(ROOT / name) == row['sha256']

archive_dir = CLOUD / 'evidence/x64-decline-unified-failure-v1'
archive_review = read(archive_dir / 'archive-review.json')
assert sha(archive_dir / 'archive-review.json') == '43d16a516f9a969be1a7574df10c8cab0370cf94471d68bfb0a01b72cd39831c'
assert sha(archive_dir / 'actual-failed-build.tar.gz') == archive_review['archive_sha256']
assert archive_review['original_build_source_or_controls_modified'] is False
archive_manifest = read(archive_dir / 'archive-manifest.json')
for name, row in archive_manifest['controls'].items():
    assert sha(archive_dir / row['snapshot']) == row['sha256']
    if Path(name) != TARGET:
        assert sha(Path(name)) == row['sha256']

spec = importlib.util.spec_from_file_location('dependencies', CLOUD / 'rocq_dependencies.py')
deps = importlib.util.module_from_spec(spec)
spec.loader.exec_module(deps)
old_plan = read(CLOUD / 'x64-decline-unified-linux-dependencies-v1.json')
old_pins = read(CLOUD / 'x64-decline-unified-linux-source-pins-v1.json')
new_plan = deps.plan(['X64DeclineUnified'], root=ROOT)
new_pins = {module: row['sha256'] for module, row in new_plan['modules'].items()}
expected_plan = copy.deepcopy(old_plan)
expected_plan['modules']['X64DeclineUnified']['sha256'] = sha(TARGET)
assert new_plan == expected_plan
expected_pins = dict(old_pins, X64DeclineUnified=sha(TARGET))
assert new_pins == expected_pins
assert new_plan['module_count'] == 8
assert sum(len(row['imports']) for row in new_plan['modules'].values()) == 21
plan_path = CLOUD / 'x64-decline-unified-linux-dependencies-v2.json'
pins_path = CLOUD / 'x64-decline-unified-linux-source-pins-v2.json'
write(plan_path, new_plan)
write(pins_path, new_pins)

proposal = read(CLOUD / 'x64-decline-unified-source-plan-v1.json')
proposal['recorded_utc'] = datetime.datetime.now(datetime.timezone.utc).isoformat()
proposal['status'] = 'tactic_only_repair_source_preparation_uncompiled_pending_independent_review_and_root_launch'
proposal['target_sha256'] = sha(TARGET)
proposal['plan_sha256'] = sha(plan_path)
proposal['source_pins_sha256'] = sha(pins_path)
proposal['failed_v1_archive_sha256'] = archive_review['archive_sha256']
proposal['failed_v1_archive_review_sha256'] = sha(archive_dir / 'archive-review.json')
proposal['preserved_old_source_sha256'] = OLD_SHA
proposal['repaired_source_has_not_been_compiled'] = True
proposal['statements_unchanged'] = 22
proposal['changed_proof_only'] = 'readonly_interp_frame: explicit constructor binders and test cc'
proposal['pending'][0] = 'independent tactic-only repair/source preservation review'
proposal['old_sources_and_evidence_unchanged'] = True
proposal['preservation_scope'] = 'Old failed target bytes, plans, controls and full failed build remain immutable in snapshots/archive; only current target proof body changed.'
argv = proposal['proposed_command_argv_not_executed']
argv[argv.index('--plan') + 1] = str(plan_path.relative_to(ROOT))
argv[argv.index('--source-pins') + 1] = str(pins_path.relative_to(ROOT))
argv[argv.index('--build') + 1] = '/workspace/.proof-native/linux-x64-decline-unified-v2'
assert not Path(argv[argv.index('--build') + 1]).exists()
proposal_path = CLOUD / 'x64-decline-unified-source-plan-v2.json'
write(proposal_path, proposal)

for path in (TARGET, plan_path, pins_path, proposal_path):
    with (HERE / ('after-' + path.name)).open('xb') as out:
        out.write(path.read_bytes())
with (HERE / 'tactic-only.diff').open('x') as out:
    out.writelines(difflib.unified_diff(before.splitlines(True), after.splitlines(True),
                                     fromfile='frozen-v1/X64DeclineUnified.v', tofile='repaired-v2/X64DeclineUnified.v'))
statements = {name: digest((name + body).encode()) for name, body in old_statements}
write(HERE / 'statement-preservation.json', {
    'count': 22, 'all_equal': True, 'statements_sha256': statements,
    'outside_proof_bodies_before_after_sha256': digest(old_outside.encode()),
    'changed_proof_ordinal_one_based': 14, 'changed_proof': 'readonly_interp_frame',
    'method': 'Exact equality of all bytes outside 22 Proof/Qed bodies and exact equality of all 22 declaration headers; only the authorized two replacements differ.'})
record = {
    'schema': 'x64_decline_unified_tactic_only_repair_v2',
    'status': 'source_only_repair_prepared_pending_independent_review_and_actual_fresh_replay',
    'recorded_utc': proposal['recorded_utc'],
    'failure': {'line': 185, 'actual_bound_name': 'condition0 : condition',
                'written_identifier': 'condition', 'written_identifier_type': 'Set',
                'diagnosis': 'Automatic constructor binder was renamed to avoid the condition type; the tactic accidentally referred to the type name.',
                'archive': str((archive_dir / 'actual-failed-build.tar.gz').relative_to(ROOT)),
                'archive_sha256': archive_review['archive_sha256'],
                'archive_review_sha256': sha(archive_dir / 'archive-review.json')},
    'repair': {'old_sha256': OLD_SHA, 'new_sha256': sha(TARGET),
               'proof': 'readonly_interp_frame', 'change': 'Explicit constructor binders r z / r t / cc target / empty; branch test uses cc.',
               'all_22_statements_unchanged': True, 'all_nonproof_bytes_unchanged': True,
               'new_premises_or_definitions': False, 'only_one_proof_body_changed': True},
    'blast_radius': {'module_count': 8, 'import_edges': 21,
                     'only_changed_source_pin': 'X64DeclineUnified',
                     'other_7_source_rows_unchanged': True,
                     'new_build_must_use_original_full_artifact54_origin': True,
                     'failed_extension_reuse_resume_or_chaining_permitted': False,
                     'expected_reused_origin_modules': 6,
                     'expected_fresh_compiles': ['X64DeclineBytes', 'X64DeclineUnified']},
    'files_sha256': {str(p.relative_to(ROOT)): sha(p) for p in [TARGET, plan_path, pins_path, proposal_path,
                       HERE / 'prepare.py', HERE / 'statement-preservation.json', HERE / 'tactic-only.diff']},
    'provisional_source_parser_used': True, 'authoritative_coqdep_run': False,
    'compiler_or_kernel_invoked': False, 'proof_lock_taken': False,
    'proof_acceptance': False, 'full_port_complete': False}
write(HERE / 'source-preparation.json', record)
for path in HERE.iterdir():
    if path.is_file():
        path.chmod(0o444)
print(json.dumps({'source_sha256': sha(TARGET), 'plan_sha256': sha(plan_path),
                  'pins_sha256': sha(pins_path), 'proposal_sha256': sha(proposal_path),
                  'record_sha256': sha(HERE / 'source-preparation.json')}, indent=2))
