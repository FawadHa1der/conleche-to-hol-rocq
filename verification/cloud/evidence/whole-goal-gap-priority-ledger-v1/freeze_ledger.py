#!/usr/bin/env python3
"""Repository-only metadata derivation for this additive planning packet."""
import hashlib
import json
import os
from pathlib import Path
import stat

ROOT = Path(__file__).resolve().parents[4]
OUT = Path(__file__).resolve().parent
DOC = 'verification/cloud/WHOLE_GOAL_GAP_PRIORITY_LEDGER_V1.md'
INPUTS = '''UPSTREAM.lock.json
verify_all.sh
verification/cloud/CONTINUE.md
verification/CLOUD_HANDOFF.json
verification/STATUS.md
verification/RESULTS.json
verification/cloud/PROGRESS.md
verification/cloud/continuation-obligation-review.md
verification/actual-static-inputs-obligations.md
verification/ambient-predecessor-obligations.md
verification/x64/checker-source-checkpoint.json
verification/x64/checker-complete-driver-checkpoint.json
verification/x64/checker-staged-entry-checkpoint.json
verification/x64/checker-arena-entry-checkpoint.json
verification/x64/checker-arena-storage-checkpoint.json
verification/x64/front-line-rec-checkpoint.json
verification/x64/checker-typed-name-string-projection-checkpoint.json
verification/logs/rocq-parallel-worker-claim-machine-closure-checkpoint.json
verification/logs/rocq-parallel-main-stored-drain-closure-checkpoint.json
verification/logs/rocq-complete-parser-errors-and-byte-output-checkpoint.json
verification/logs/rocq-owner-stream-foundation-checkpoint.json
verification/logs/hol-native-dynamic-restore-stage2-proof-proposal-v4.json
verification/logs/hol-native-dynamic-restore-stage3-restoration-plan-v1.json
verification/logs/hol-fitted-actual-graph-induction-checkpoint.json
verification/logs/hol-parser-projection-table-obligations-20261201.json
verification/logs/hol-forward-context-availability-review-v1.json
verification/logs/hol-forward-table-invariant-source-review-v1.json
verification/logs/hol-forward-full-runtime-source-review-v1.json
verification/logs/x64-install-guard-graph-preservation-next-obligations.json
verification/logs/x64-install-guard-preservation-next-obligations.json
verification/cloud/typed-string-push-writer-cloud-milestone-v1.json
verification/cloud/hol-static32-actual-milestone-v1.json
verification/cloud/remaining100-linux-plan-v3.json
verification/cloud/WORKER_HELD_ENTRY_PHYSICAL_SCOPE_AUDIT_V1.md
verification/cloud/WORKER_REFINED_QUEUE_COUNT_STATEMENTS_V1.md
verification/cloud/worker-stop-suffix-root-source-review-v1.json
verification/cloud/name-promotion-actual-f8-source-design-v1.json
verification/cloud/NATIVE_HELPER_BUILD_WORKER_DESIGN_V1.md
verification/cloud/NATIVE_CHALLENGE_SCOPE_SOURCE_INVESTIGATION_V1.md
verification/cloud/NATIVE_EXPLICIT_TARGET_WORKFLOW_DESIGN_V1.md
verification/cloud/native-challenge-scope-root-design-direction-v1.json
verification/cloud/NATIVE_EXPLICIT_THEOREM_AUDIT_SOURCE_SPEC_V1.md
verification/cloud/native-explicit-theorem-audit-independent-source-review-v1.json
verification/cloud/evidence/native-challenge-scope-source-v1/sources/conleche/ConLeche/Challenge.lean
verification/cloud/evidence/native-challenge-scope-source-v1/sources/conleche/ConLeche/MainTheorem.lean
verification/cloud/evidence/native-challenge-scope-source-v1/sources/conleche/tests/challenge.sh
verification/cloud/evidence/native-challenge-scope-source-v1/sources/conagua/lakefile.toml
rocq/X64.v
rocq/X64Layout.v
rocq/AguaLProgramCompiler.v
rocq/AguaLDriverProgram.v
rocq/SourceParallelWorkerClaimMachine.v
rocq/SourceCompleteFast.v
hol-light/source_fitted_actual_root_readback.ml
hol-light/source_projection_installed_datum_exact.ml
hol-light/source_projection_available_table_invariant.ml
hol-light/source_projection_available_block_history_joined.ml'''.splitlines()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def read_repo(relative):
    p = ROOT / relative
    if p.resolve() != p or not stat.S_ISREG(p.lstat().st_mode):
        raise ValueError('not canonical regular repository input: ' + relative)
    before = p.stat()
    data = p.read_bytes()
    after = p.stat()
    sig = lambda s: (s.st_dev, s.st_ino, s.st_mode, s.st_size, s.st_mtime_ns, s.st_ctime_ns)
    if sig(before) != sig(after) or len(data) != after.st_size:
        raise ValueError('changed input during read: ' + relative)
    return data


def write_new(relative, data):
    p = ROOT / relative
    with p.open('xb') as f:
        f.write(data)
    assert p.read_bytes() == data


def emit(relative, obj):
    write_new(relative, (json.dumps(obj, indent=2, sort_keys=True) + '\n').encode())


data = {p: read_repo(p) for p in INPUTS}
pins = {p: {'sha256': digest(v), 'bytes': len(v)} for p, v in data.items()}
write_new(str(OUT.relative_to(ROOT) / 'PROGRESS.snapshot.md'), data['verification/cloud/PROGRESS.md'])
s2 = json.loads(data['verification/logs/hol-native-dynamic-restore-stage2-proof-proposal-v4.json'])
s3 = json.loads(data['verification/logs/hol-native-dynamic-restore-stage3-restoration-plan-v1.json'])
plan = json.loads(data['verification/cloud/remaining100-linux-plan-v3.json'])
compile_inputs = sorted({Path(a).name for row in plan['recipe'] for a in row['command']
                         if isinstance(a, str) and a.endswith('.ml')})
stage2 = s2['load_units']
stage3 = [x['unit'] for x in s3['ordered_sources']]
intersections = {key: [u for u in units if u.lower() + '.ml' in compile_inputs]
                 for key, units in [('stage2', stage2), ('stage3', stage3)]}
assert intersections == {'stage2': [], 'stage3': []}
missing = [x['unit'] for x in s3['interface_plan']['missing_cohort_original_interfaces']]
assert missing == ['Source_shift_iota_run', 'Source_shift_core_app',
                   'Source_shift_core_projection', 'Source_shift_core_body']
claims = {
    'schema': 'whole_goal_gap_priority_ledger_v1',
    'status': 'repository_only_additive_audit_planning',
    'full_port_complete': False,
    'proof_acceptance': False,
    'actual_execution': False,
    'resource_approval': False,
    'launch_authorization': False,
    'runtime_reads': False,
    'historical_controls_mutated': False,
    'scope_limit': 'Major remaining-obligation roadmap; not an exhaustive new theorem census or historical audit replay.',
    'document': {'path': DOC, 'sha256': digest(read_repo(DOC))},
    'input_count': len(pins),
    'input_pins': 'verification/cloud/evidence/whole-goal-gap-priority-ledger-v1/input-pins.json',
    'status_snapshot': {'path': str(OUT.relative_to(ROOT) / 'PROGRESS.snapshot.md'),
                        'sha256': pins['verification/cloud/PROGRESS.md']['sha256'],
                        'semantics': 'Point-in-time repository status; no actual terminal inference from running jobs.'},
    'priority_order': ['G01-current-exact-acceptance', 'G02-unified-Main-suffix',
                       'G03-arena-lifetimes-installed-fold', 'G04-HOL-dynamic-stages',
                       'G05-HOL-GraphRecKit-inductives', 'G06-explicit-native-provider-audits',
                       'G07-native-identity-progress-errors', 'G08-actual-x64-capstone',
                       'G09-parser-error-primitive-physical-seams', 'G10-final-obligation-map-audits'],
    'D': {'state': 'unmet', 'legacy_worker_mandatory': True,
          'named_in_original_handoff_as_D': False,
          'explicit_workflow_preserves_original_default_gate': True,
          'full_goal_obligation_mapping': 'Must remain explicit and unresolved; no authority to waive or classify as optional.',
          'waiver': False, 'satisfied_by_explicit_targets': False,
          'evidence_based_Challenge_intent': 'Pinned source and challenge.sh explicitly describe two sorry statements and separate MainTheorem proofs; ConAgua default globs select Challenge.',
          'overall_goal_impossible_claim': False},
    'already_checked_not_missing': [
        'Historical 1819 exact source inlining and 1819 actual function compiler equations.',
        'Historical complete sequential ca_start / both calls / ACCEPT / AbiCall under Host.',
        'Historical complete actual Fast parser success/failure diagnostics and unrestricted SourceCompleteFast foundation.',
        'Historical fifth graph law under explicit static-input premises.',
        'Fresh Cloud seven push/writer targets and HOL table21 support within accepted prefix242.'
    ],
    'pure_derivations': {'hol100_compiler_source_basenames_count_including_controls': len(compile_inputs),
                         'hol100_stage_source_overlap': intersections,
                         'historical_stage3_missing_original_interfaces': missing,
                         'no_generated_definition_count_inferred': True}
}
for p, original in data.items():
    if p == 'verification/cloud/PROGRESS.md':
        continue
    assert read_repo(p) == original, 'Input changed before freeze: ' + p
emit(str(OUT.relative_to(ROOT) / 'input-pins.json'), pins)
emit(str(OUT.relative_to(ROOT) / 'pure-derivations.json'), {
    'compiled_source_basenames': compile_inputs,
    'stage2_load_units': stage2, 'stage3_source_units': stage3,
    'intersection': intersections, 'missing4': missing,
    'scope': 'JSON recipe/source-name selection only; no compiler, initializer, proof or external path dereference.'})
emit('verification/cloud/whole-goal-gap-priority-ledger-v1.json', claims)
files = [DOC, 'verification/cloud/whole-goal-gap-priority-ledger-v1.json']
files += [str(p.relative_to(ROOT)) for p in sorted(OUT.iterdir()) if p.is_file()]
manifest = {p: {'sha256': digest(read_repo(p)), 'bytes': len(read_repo(p))} for p in files}
emit(str(OUT.relative_to(ROOT) / 'manifest.json'), {
    'schema': 'whole_goal_gap_priority_ledger_manifest_v1', 'files': manifest,
    'full_port_complete': False, 'actual_proof_or_runtime_execution': False})
print(json.dumps({'inputs': len(pins), 'manifest_files': len(manifest),
                  'ledger_sha256': digest(read_repo('verification/cloud/whole-goal-gap-priority-ledger-v1.json')),
                  'manifest_sha256': digest(read_repo(str(OUT.relative_to(ROOT) / 'manifest.json')))}, indent=2))
