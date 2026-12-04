#!/usr/bin/env python3
"""Source-only recipe generation from repository metadata and archived JSON.

Does not import production validators, inspect native paths, read object members,
prepare a proof generation, launch a tool, or acquire a proof lock.
"""
import ast
import hashlib
import json
import os
from pathlib import Path
import tarfile

ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = ROOT / 'verification/cloud'
OUT = CLOUD / 'evidence/failed-main-prefix1713-launch-source-v1'
FLAGS = {'proof_acceptance': False, 'full_port_complete': False, 'usable_as_origin': False}
GIB = 1024 ** 3

def sha(path):
    if str(path).startswith('/workspace/.proof-native'):
        raise RuntimeError('source-only candidate cannot read native paths')
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def read(path):
    if str(path).startswith('/workspace/.proof-native'):
        raise RuntimeError('source-only candidate cannot read native paths')
    return json.loads(Path(path).read_text())

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def write(path, value):
    data = (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()
    with Path(path).open('xb') as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())
    Path(path).chmod(0o444)
    return hashlib.sha256(data).hexdigest()

def text(path, value):
    with Path(path).open('x') as stream:
        stream.write(value)
        stream.flush()
        os.fsync(stream.fileno())
    Path(path).chmod(0o444)
    return sha(path)

def descriptor(path, digest=None):
    return {'path': str(path), 'sha256': digest if digest is not None else sha(path)}

design = read(CLOUD / 'rocq-failed-main-closed-prefix-design-v1.json')
clearance = CLOUD / 'rocq-failed-main-prefix-root-source-review-v2.json'
require(sha(clearance) == '0b1f42d8595623be69692eba56048d94a03b0b3e24af777937f9291e3ad5db40', 'root source clearance changed')
require(read(clearance)['source_review_passed'] is True, 'source clearance missing')
preserved = CLOUD / 'evidence/worker-count-decision-main-failure-v1'
inventory_path = preserved / 'inventory-before.json'
inventory = read(inventory_path)['entries']
require(sha(inventory_path) == design['input_pins']['inventory_before']['sha256'], 'archive inventory changed')
require(sha(preserved / 'inventory-after.json') == sha(inventory_path), 'historical before/after differ')
archive_manifest = read(preserved / 'archive-manifest.json')
archive = Path(archive_manifest['archive']['path'])
require(archive_manifest['archive']['sha256'] == design['input_pins']['archive']['sha256'], 'historical archive pin differs')
require(sha(preserved / 'archive-manifest.json') == design['input_pins']['archive_manifest']['sha256'], 'archive manifest changed')

# Only selected JSON members are extracted/deserialized. Other gzip/tar members
# are skipped by the stream reader; no .vo member is opened or interpreted.
markers = {name for name in inventory if name.startswith('generation/compiled/') and name.endswith('.json')}
wanted = markers | {'generation/coqdep.json', 'generation/identity.json', 'generation/request.json',
                    'generation/main-partial-extension-result.json', 'generation/source-plan.json',
                    'generation/source-pins.json'}
selected, selected_hashes = {}, {}
with tarfile.open(archive, mode='r|gz') as stream:
    for member in stream:
        if member.name not in wanted:
            continue
        require(member.isfile() and member.name not in selected, 'nonregular or duplicate selected JSON')
        data = stream.extractfile(member).read()
        digest = hashlib.sha256(data).hexdigest()
        require(digest == inventory[member.name]['sha256'], 'archived JSON bytes differ: ' + member.name)
        selected[member.name] = json.loads(data)
        selected_hashes[member.name] = digest
require(set(selected) == wanted, 'selected JSON members missing')
plan = selected['generation/source-plan.json']
identity = selected['generation/identity.json']
request = selected['generation/request.json']
result = selected['generation/main-partial-extension-result.json']
order = selected['generation/coqdep.json']['order']
require(len(order) == len(set(order)) == len(plan['modules']) == 1722, 'full old order differs')
require(set(order) == set(plan['modules']), 'full old source set differs')
completed = order[:len(markers)]
require(len(completed) == 1713 and {Path(n).stem for n in markers} == set(completed), 'marker set is not exact1713 actual-sort prefix')
reused = sorted(identity['reused_modules'])
require(len(reused) == 269 and set(reused) <= set(completed), 'reuse269 differs')
kinds = {'compiled': 0, 'reused_partial_certificate': 0}
for name in completed:
    row = selected['generation/compiled/' + name + '.json']
    expected_kind = 'reused_partial_certificate' if name in reused else 'compiled'
    require(row['module'] == name and row['kind'] == expected_kind, 'marker identity/kind differs')
    require(row['source_sha256'] == plan['modules'][name]['sha256'], 'marker source pin differs')
    require(set(plan['modules'][name]['imports']) <= set(completed), 'completed sources not closed')
    kinds[expected_kind] += 1
require(kinds == {'compiled': 1444, 'reused_partial_certificate': 269}, 'lineage partition differs')
depended = {d for n in completed for d in plan['modules'][n]['imports']}
frontier = [n for n in completed if n not in depended]
require(frontier == ['SourceParallelWorkerStopAvailability'], 'maximal frontier differs')
closure, stack = set(), list(frontier)
while stack:
    name = stack.pop()
    if name not in closure:
        closure.add(name)
        stack.extend(plan['modules'][name]['imports'])
require(closure == set(completed), 'frontier does not cover exact1713 closure')
require(order[1713:] == design['archive_inspection']['uncompleted_suffix_in_actual_order'], 'failed suffix differs')
require(result['status'] == 'not_passed' and len(result['commands']) == 1447, 'failed result metadata differs')
require(result['commands'][-1] == design['failed_generation_anchors']['failed_receipt'], 'failed receipt reference differs')
require(plan['modules'][order[1713]]['sha256'] == 'fb07e024922de49bbb5a14d7a76cb87bb44902ebb277e2e37d4b7b05915a53e4', 'old failed source differs')
repair_review_path = CLOUD / 'worker-queue-mutex-availability-repair-root-source-review-v1.json'
require(sha(repair_review_path) == 'c4856b37ef0dfbc2d36d3423b80ee7a91e3a00014bf7194d21d355c4f6d3f2a3', 'repair review changed')
repair_review = read(repair_review_path)
require(repair_review['source_before']['sha256'] == plan['modules'][order[1713]]['sha256'], 'repair history before differs')
require(repair_review['source_after']['sha256'] == 'a0cd01bf4a4a17b8cb6295ea0b54e0ad6cb5cf764c511c9fc7e44f239466f4da', 'repair history after differs')

old_build = Path(request['build'])
prefix = request['prefix']
launch = CLOUD / 'worker-count-decision-main-root-launch-plan-v1.json'
old_launch = read(launch)
require(sha(launch) == design['failed_generation_anchors']['literal_root_launch_plan_sha256'], 'old launch changed')
require(sorted(old_launch['source_topology_reuse_candidates']) == reused, 'old launch reuse differs')
bindings = {
    'result': descriptor(old_build / 'main-partial-extension-result.json', selected_hashes['generation/main-partial-extension-result.json']),
    'identity': descriptor(old_build / 'identity.json', selected_hashes['generation/identity.json']),
    'request': descriptor(old_build / 'request.json', selected_hashes['generation/request.json']),
    'launch': descriptor(launch),
    'outer': descriptor(CLOUD / 'evidence/worker-count-decision-main-terminal-v1/outer-session-collection.json'),
    'archive_manifest': descriptor(preserved / 'archive-manifest.json'),
    'inventory_before': descriptor(inventory_path),
    'inventory_after': descriptor(preserved / 'inventory-after.json'),
    'archive': descriptor(archive, archive_manifest['archive']['sha256']),
}
origin = {'schema': 'rocq_failed_main_prefix_origin_v2', 'prefix': prefix, 'bindings': bindings,
          'boundary': {'completed': completed, 'failed': order[1713], 'suffix': order[1713:],
                       'reused': reused, 'frontier': frontier}, **FLAGS}
origin_path = CLOUD / 'failed-main-prefix1713-origin-spec-v1.json'
origin_sha = write(origin_path, origin)

freeze = read(CLOUD / 'evidence/failed-main-prefix-candidate-v2/source-freeze.json')
source_pins = {**freeze['preserved_helpers'], **{n: h for n, h in freeze['sources'].items()
              if n in ('rocq_failed_main_prefix_common_v2.py', 'rocq_failed_main_prefix_v2.py', 'review_rocq_failed_main_prefix_v2.py')}}
for name, digest in source_pins.items():
    require(sha(CLOUD / name) == digest, 'frozen source differs: ' + name)
producer = CLOUD / 'rocq_failed_main_prefix_v2.py'
runner = CLOUD / 'linux_job.py'
python = old_launch['python']
python_path, python_sha = python['resolved_path'], python['sha256']

# Both wrappers use the same exact data program. It is syntax-checked here but
# NOT executed. Absolute Python/source hashes are rechecked only at future launch.
guard = '''import sys, os, hashlib, runpy
from pathlib import Path
if not sys.flags.isolated or not sys.flags.ignore_environment or not sys.flags.no_user_site or sys.flags.optimize != 0 or not sys.dont_write_bytecode:
    raise RuntimeError("isolated unoptimized Python with bytecode disabled required")
expected_python = PYTHON_PATH
expected_python_sha = PYTHON_SHA
actual_python = Path(sys.executable).resolve(strict=True)
if str(actual_python) != expected_python or hashlib.sha256(actual_python.read_bytes()).hexdigest() != expected_python_sha:
    raise RuntimeError("reviewed Python interpreter changed")
for name, value in os.environ.items():
    if value and (name in ("COQPATH", "ROCQPATH", "OCAMLPARAM", "OCAMLRUNPARAM", "GLIBC_TUNABLES", "PYTHONOPTIMIZE") or name.startswith(("LD_", "DYLD_"))):
        raise RuntimeError("unsupported active launch override: " + name)
allowed = ALLOWED_SCRIPTS
if len(sys.argv) < 3 or sys.argv[1] not in allowed or sys.argv[2] != allowed[sys.argv[1]]:
    raise RuntimeError("exact reviewed script and digest required")
script = Path(sys.argv[1])
if script.resolve(strict=True) != script or hashlib.sha256(script.read_bytes()).hexdigest() != sys.argv[2]:
    raise RuntimeError("reviewed script path or bytes changed")
sys.argv = [str(script), *sys.argv[3:]]
sys.path.insert(0, str(script.parent))
runpy.run_path(str(script), run_name="__main__")
'''.replace('PYTHON_PATH', repr(python_path)).replace('PYTHON_SHA', repr(python_sha)).replace('ALLOWED_SCRIPTS', repr({str(runner): source_pins[runner.name], str(producer): source_pins[producer.name]}))
ast.parse(guard)
guard_path = OUT / 'guard-program-v1.py'
guard_sha = text(guard_path, guard)
def guarded(script, *args):
    return [python_path, '-I', '-B', '-c', guard, str(script), source_pins[script.name], *args]

build = Path('/workspace/.proof-native/worker-count-decision-prefix1713-v1')
prepare_evidence = '/workspace/.proof-native/worker-count-decision-prefix1713-prepare-v1-evidence'
prepare_log = '/workspace/.proof-native/cloud-bootstrap/main-prefix1713-prepare-v1.log'
execute_log = '/workspace/.proof-native/cloud-bootstrap/main-prefix1713-execute-v1.log'
prepare_path = CLOUD / 'failed-main-prefix1713-preparation-launch-candidate-v1.json'
execute_path = CLOUD / 'failed-main-prefix1713-execute-launch-candidate-v1.json'
controls = ['request.json', 'origin-spec.json', 'runtime-environment.json', 'origin-info.json',
            'source-plan.json', 'origin-index.json', 'copy-manifest.json', 'preflight.json']
input_pins = {row['path']: row['sha256'] for row in bindings.values()}
input_pins.update({str(CLOUD / name): digest for name, digest in source_pins.items()})
for path in (origin_path, guard_path, clearance, CLOUD / 'rocq-failed-main-prefix-independent-source-review-v2.json',
             CLOUD / 'worker-count-decision-linux-dependencies-v2.json', CLOUD / 'worker-count-decision-linux-source-pins-v2.json'):
    input_pins[str(path)] = sha(path)
input_pins[python_path] = python_sha
# Self input has no self-referential embedded hash: root review pins this whole
# candidate; the unchanged runner records its actual hash in the outer request.
inputs = sorted([*input_pins, str(prepare_path)])
outputs = [str(build / name) for name in controls]
child_argv = guarded(producer, 'prepare', '--origin-spec', str(origin_path), '--origin-spec-sha256', origin_sha, '--build', str(build))
runner_args = ['--cwd', str(ROOT), '--evidence', prepare_evidence,
               '--timeout', '1800', '--rss-gib', '2', '--reserve-gib', '7', '--lock', '/workspace/.proof-linux/proof.lock']
for path in inputs:
    runner_args += ['--input', path]
for path in outputs:
    runner_args += ['--output', path]
outer_argv = guarded(runner, *runner_args, '--', *child_argv)
common = {
    'status': 'source_candidate_not_authorized_or_launched', 'build': str(build), 'prefix': prefix,
    'root_source_clearance': descriptor(clearance), 'source_pins': source_pins,
    'origin_spec': descriptor(origin_path), 'guard_program': descriptor(guard_path),
    'python': {'path': python_path, 'sha256': python_sha, 'origin': 'pinned historical Main root launch; current recheck deferred',
               'flags': ['-I', '-B'], 'required_optimization_level': 0, 'current_executable_read': False},
    'actual_path_absence_or_alias_checks_performed': False, 'actual_preparation': False,
    'actual_execution': False, 'actual_prefix_or_failed_build_read': False, 'proof_lock_acquired': False,
    'new_request_sha256': None, 'new_preflight_sha256': None, 'certificate_exists': False,
    'no_automatic_retry_or_resume': True, **FLAGS,
}
prepare = {**common, 'schema': 'failed_main_prefix1713_preparation_launch_candidate_v1',
    'command_argv': outer_argv, 'producer_command_argv': child_argv, 'cwd': str(ROOT),
    'outer_log': prepare_log, 'outer_evidence': prepare_evidence,
    'outer_policy': {'timeout_seconds': 1800.0, 'rss_cap_bytes': 2 * GIB, 'reserve_bytes': 7 * GIB,
                     'sampling_seconds': 0.1, 'minimum_measured_admission_bytes': 9 * GIB},
    'outer_runner': descriptor(runner), 'shared_lock': '/workspace/.proof-linux/proof.lock',
    'runner_input_paths': inputs, 'expected_input_sha256_except_self': input_pins,
    'self_input_binding': 'Exact candidate SHA supplied by subsequent independent/root review; recorded in actual outer runner request.',
    'runner_expected_output_paths': outputs,
    'output_coverage': {'outer_runner_hashes_exact_bounded_controls': controls,
        'outer_runner_does_not_claim_complete_copy_file_set': True,
        'producer_must_verify_full_1713_source_and_object_pairs': True,
        'producer_must_verify_all_1713_copy_lineages_and_origin_snapshots': True,
        'producer_must_reconstruct_all_originals_before_and_after': True,
        'copied_source_files': 1713, 'copied_object_files': 1713, 'copy_record_files': 1713,
        'origin_snapshot_file_count': None, 'origin_snapshot_count_derived_and_checked_at_actual_prepare': True},
    'prelaunch_requirements': ['Independent and root concrete-plan review; root assigns the sole serial slot.',
        'Check exact canonical Python and source/control hashes; reject optimization/runtime overrides.',
        'Require fresh canonical destination, preparation evidence directory and log; no old attempt or parent alias.',
        'Use frozen linux_job with exact listed inputs/outputs and unchanged shared lock; measured headroom>=9GiB.',
        'Never restore old working-tree QueueMutex source: archived failed fb07 and repaired current a0cd are distinct.',
        'Preparation launches no proof tool; its mandatory full producer audit supplies coverage beyond the bounded outer output list.',
        'Collect actual outer exit and raw receipt/log; independently verify request/preflight and complete copies before concrete execute planning.'],
    'resource_sufficiency_claimed': False, 'outer_receipt_is_not_a_kernel_certificate': True,
}
prepare_sha = write(prepare_path, prepare)
future_args = ['execute', '--build', str(build), '--request-sha256', {'requires': 'actual_verified_request_sha256'},
               '--preflight-sha256', {'requires': 'actual_verified_preflight_sha256'}]
execute = {**common, 'schema': 'failed_main_prefix1713_execute_launch_candidate_v1',
    'command_argv': None, 'command_argv_template': guarded(producer, *future_args), 'cwd': str(ROOT),
    'outer_log': execute_log, 'preparation_candidate': descriptor(prepare_path, prepare_sha),
    'launchable': False, 'not_a_literal_command_until_both_anchors_are_actual': True,
    'outer_shared_runner': None, 'outer_lock': None,
    'lock_reason': 'Dedicated producer invokes three unchanged shared-runner children in sequence; an outer shared lock would deadlock/refuse those inner acquisitions.',
    'exact_roles': ['coqdep_sort', 'coqdep_adjacency', 'recursive_kernel'],
    'inner_evidence': str(build / 'evidence'),
    'dependency_policy': {'timeout_seconds': 120, 'rss_cap_bytes': GIB, 'reserve_bytes': 7 * GIB},
    'kernel_policy': {'timeout_seconds': 3600, 'rss_cap_bytes': 16 * GIB, 'reserve_bytes': 7 * GIB},
    'expected_runtime_environment': {**identity['runtime'], 'PATH': prefix + '/bin',
        'LANG': 'C', 'LC_ALL': 'C', 'TZ': 'UTC', 'HOME': str(build / 'runtime-home'), 'TMPDIR': str(build / 'runtime-tmp')},
    'actual_runtime_environment_manifest_sha256': None,
    'maximum_measured_admission_requirement_bytes': 23 * GIB,
    'whole_recursive_kernel_targets': frontier, 'whole_recursive_kernel_modules': 1713,
    'terminal_elapsed_must_not_exceed_unchanged_role_cap': True,
    'future_steps': ['Successful bounded preparation and separately retained actual outer exit/receipt required.',
        'Read-only verify_prepared against actual request/preflight hashes; root review pins concrete execute argv in a NEW record.',
        'Root assigns serial slot and validates fresh execution/log state, full exact environment, Python flags/hash and all original inputs.',
        'Direct isolated producer execute; two fresh dependency checks and complete frontier recursive kernel mandatory.',
        'Independent completed auditor and actual outer exit plus post-exit group observation remain separate.',
        'No future consumer is authorized or implemented by this candidate.'],
    'resource_sufficiency_claimed': False,
}
execute_sha = write(execute_path, execute)
metadata_review = {
    'schema': 'failed_main_prefix1713_launch_source_preparation_v1',
    'status': 'concrete_source_candidates_pending_independent_and_root_review',
    'generator': descriptor(Path(__file__)), 'root_source_clearance': descriptor(clearance),
    'origin_spec': descriptor(origin_path), 'preparation_candidate': descriptor(prepare_path),
    'execute_candidate': descriptor(execute_path), 'guard_program': descriptor(guard_path),
    'archive_descriptor': archive_manifest['archive'], 'whole_archive_hash_freshly_recomputed': False,
    'selected_archived_json_member_sha256': selected_hashes,
    'selected_archived_json_members': len(selected), 'object_members_opened_or_extracted': 0,
    'boundary': {'completed': 1713, 'original_plan': 1722, 'lineage_counts': kinds, 'frontier': frontier,
                 'failed': order[1713], 'excluded_suffix': order[1713:]},
    'exact_full_plan_pins': {'plan': selected_hashes['generation/source-plan.json'], 'pins': selected_hashes['generation/source-pins.json']},
    'historical_failed_queue_source_sha256': plan['modules'][order[1713]]['sha256'],
    'repaired_current_queue_source_sha256_from_frozen_review': 'a0cd01bf4a4a17b8cb6295ea0b54e0ad6cb5cf764c511c9fc7e44f239466f4da',
    'current_queue_source_read_or_modified': False,
    'repair_review': descriptor(repair_review_path),
    'mathematical_scope': design['mathematical_scope'],
    'actual_runtime_or_provenance_verifier_invoked': False,
    'actual_native_path_or_prefix_read': False, 'actual_preparation': False,
    'real_compiler_dependency_or_kernel_launched': False, 'proof_lock_acquired': False, **FLAGS,
}
report_sha = write(OUT / 'source-preparation.json', metadata_review)
for directory in (OUT, CLOUD):
    fd = os.open(directory, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)
print(json.dumps({'origin_sha256': origin_sha, 'prepare_candidate_sha256': prepare_sha,
                  'execute_candidate_sha256': execute_sha, 'source_preparation_sha256': report_sha,
                  'selected_json_members': len(selected), 'completed': 1713, **FLAGS}, sort_keys=True))
