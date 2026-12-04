"""Repository-only metadata preparation; no live generation/prefix/object reads."""
import copy
import hashlib
import json
from pathlib import Path

ROOT = Path('/workspace/conleche-to-hol-rocq')
C = ROOT / 'verification/cloud'
E = C / 'evidence/hol-remaining100-outer-source-v4'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())

old = read(C / 'remaining100-outer-launch-candidate-v3.json')
plan = copy.deepcopy(old)
plan.update(schema='hol_remaining100_conditional_outer_launch_plan_v4',
            status='source_only_after_exact_native_and694failures_pending_reviews',
            scope='Scheduling only after the two exact collected failures and recorded/live group absence. Neither failure is accepted or usable as a new proof origin; no retry, native acceptance, 694 kernel/correspondence acceptance or new HOL acceptance is claimed.',
            launcher='verification/cloud/evidence/launch-hol-remaining100-actual-v4.py',
            launcher_argv=['python3', '-B', 'verification/cloud/evidence/launch-hol-remaining100-actual-v4.py'],
            outer_evidence_dir=str(C / 'evidence/hol-remaining100-actual-launch-v4'))
gate = plan['predecessors']['promotion694']
build = Path(gate['build'])
local = E / 'source694/generation'
inventory = read(E / 'selected-archive-metadata-sha256.json')
assert len(inventory) == 41
for member, digest in inventory.items():
    assert member.startswith('generation/')
    assert sha(E / 'source694' / member) == digest
result = read(local / 'partial-extension-result.json')
request = read(local / 'request.json')
assert request == gate['expected_request']
last = result['commands'][-1]
receipt = read(local / Path(last['receipt']).relative_to(build))
terminal = C / 'evidence/persistent-string-promotion-actual-launch-v1'
diagnosis_path = C / 'evidence/persistent-string-promotion-failure-v1/archive-manifest.json'
diagnosis = read(diagnosis_path)
absence_path = terminal / 'failed-all-groups-absence.json'
absence = read(absence_path)
assert len(result['commands']) == len(absence['leaders']) == 37
assert len(absence['observations']) == 168
pins = {str(build / Path(member).relative_to('generation')): digest
        for member, digest in inventory.items()}
for path in (Path(gate['collection_path']), Path(gate['outcome_path']), diagnosis_path, absence_path):
    pins[str(path)] = sha(path)
pins[gate['outer_log']] = diagnosis['pins'][gate['outer_log']]
assert pins[gate['request_path']] == '507439305e12d7daffc10627d5e8971fd2bbef8edd0a15861c3bdd7924b77556'
assert pins[gate['result_path']] == '62eb7a6657ea99b34a2320115f39458b115cce62753fc010da67ab4ca5e5e1a1'
assert pins[str(diagnosis_path)] == 'be1fa08992502684803bdaf4cbef740d87fb0188e92f5d82026d731632633e1f'
assert pins[str(absence_path)] == '091d50ee6355b9e1b39d012b5c07dfc15c501837591973004c198572815ba374'
assert pins[gate['collection_path']] == '3fc4027fafa0f35dd5b3d99981e6e0e3a87ef283b3e92a6e61cdaff28415258d'
assert pins[gate['outcome_path']] == '8b49d2e2a925666a44bf70dc67bbc8a83704d311691c950b6ac0203aa66ba94d'
assert last['receipt_sha256'] == 'a566042318563cb4cac2a0fbe46e39fde2b90a46a438386ae0d6c7b04a30ba03'
gate.update(actual_terminal_collection_sha256=pins[gate['collection_path']],
            actual_terminal_outcome_sha256=pins[gate['outcome_path']],
            actual_failed_result_sha256=pins[gate['result_path']],
            expected_session_id=58410, expected_terminal_exit_code=1,
            failure_control_sha256=pins,
            failure_diagnosis_path=str(diagnosis_path),
            failed_command_reference=last,
            failed_compile_argv=receipt['command'], failed_compile_policy=receipt['policy'],
            failed_source={'staged_path': str(build / 'AguaLArenaNameLiveSliceFrame.v'),
                           'historical_repository_label': str(ROOT / 'rocq/AguaLArenaNameLiveSliceFrame.v'),
                           'historical_sha256': diagnosis['source_before_sha256'],
                           'working_tree_source_rehash_required': False},
            recorded_absence_path=str(absence_path),
            recorded_absence_schema=absence['schema'],
            recorded_absence_observation_count=168,
            recorded_receipt_group_count=37,
            original_generation_archive=diagnosis['archive'],
            kernel_executed=False, proof_acceptance=False, full_port_complete=False,
            scheduling_scope='Exact collected ordinary compile failure only. All 37 actual receipt groups must be recorded absent and observed absent again. Historical .v path labels are not current source byte requirements.')
assert gate['actual_kernel_receipt_sha256'] is None
gate['kernel_argv'] = None  # No kernel command was reached; no success-only gate remains.
plan['source_pins'][str(diagnosis_path)] = pins[str(diagnosis_path)]
for key in ('actual_job_started', 'actual_preflight_observed', 'authorized', 'ready', 'proof_acceptance', 'full_port_complete'):
    assert plan[key] is False
assert plan['predecessors']['native'] == old['predecessors']['native']
for key in ('argv', 'build_dir', 'evidence_dir', 'outer_log', 'producer_plan_sha256', 'resource_policy', 'python', 'root_review'):
    assert plan[key] == old[key]
path = C / 'remaining100-outer-launch-candidate-v4.json'
with path.open('x') as stream:
    json.dump(plan, stream, indent=2, sort_keys=True, allow_nan=False)
    stream.write('\n')
digest = sha(path)
source = C / 'evidence/launch-hol-remaining100-actual-v4.py'
text = source.read_text()
assert text.count('PENDING_FROZEN_694_FAILURE_CONTROLS') == 1
source.write_text(text.replace('PENDING_FROZEN_694_FAILURE_CONTROLS', digest))
print(json.dumps({'plan_sha256': digest, 'launcher_sha256': sha(source), 'promotion_control_pins': len(pins), 'archive_metadata_members': len(inventory), 'actual_preflight': False, 'proof_acceptance': False}))
