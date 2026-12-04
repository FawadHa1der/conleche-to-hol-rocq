"""Source-only finite-file construction. Never imports or invokes the preserver."""
import ast
import datetime
import hashlib
import json
from pathlib import Path

ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = ROOT/'verification/cloud'
HERE = CLOUD/'evidence/native-conagua-failure-preservation-request-v4'
REQUEST = CLOUD/'native-conagua-failure-preservation-request-v4.json'
CANDIDATE = CLOUD/'native-conagua-failure-preservation-launch-candidate-v4.json'
GUARD = HERE/'guard-program-v4.py'
SOURCE = CLOUD/'preserve_native_conagua_failure_v4.py'
SNAPSHOT = CLOUD/'evidence/native-conagua-failure-preserver-source-v4/preserve_native_conagua_failure_v4.py'
RUNNER = CLOUD/'linux_job.py'
DESTINATION = CLOUD/'evidence/native-conagua-default-failure-preservation-v4'
PYTHON = '/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'
PYTHON_SHA = 'fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'
SOURCE_SHA = '1df64db44e02dbdcc1623926e10e109823126c3371ceaf89cd0c08d75639dc5b'
RUNNER_SHA = 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'
FLAGS = dict(build_integrity_accepted=False, successful_native_audit_run=False,
             proof_acceptance=False, full_port_complete=False)
checked = {}


def read_checked(path, expected=None):
    path = Path(path)
    # This preparation may read only these finite, explicitly called repository files.
    if not path.is_relative_to(CLOUD):
        raise ValueError('preparation cannot read runtime trees, Python, processes or prefixes')
    raw = path.read_bytes()
    actual = hashlib.sha256(raw).hexdigest()
    if expected is not None and actual != expected:
        raise ValueError('source/metadata changed: ' + str(path))
    checked[str(path)] = actual
    return raw


def write_new(path, raw):
    with path.open('xb') as out:
        out.write(raw)
    return hashlib.sha256(raw).hexdigest()


def save(path, value):
    return write_new(path, (json.dumps(value, indent=2, sort_keys=True)+'\n').encode())


source = read_checked(SOURCE, SOURCE_SHA)
assert read_checked(SNAPSHOT, SOURCE_SHA) == source
read_checked(RUNNER, RUNNER_SHA)
extras = {
    str(CLOUD/'evidence/native-conagua-failure-preserver-source-v4/source-freeze.json'):
        '58de3e12c88bea8bebfee965432016ccd1bf318b81276c0b872691da548a8f01',
    str(CLOUD/'NATIVE_CONAGUA_FAILURE_PRESERVATION_V4.md'):
        'f0108d8115b94b57ce0ec3023f7b4c0084dc66d19573ad676dec243059d37511',
    str(CLOUD/'native-conagua-failure-preserver-independent-source-review-v4.json'):
        'c7efa88d6a75cc50a205c9fdbe369d39aeafaeb9897c25fb060fec9db12b50a0',
    str(CLOUD/'native-conagua-failure-preserver-root-source-review-v4.json'):
        'b44e85818fb252636054c6a11c698d6551aa0398e94ed46952df29bdf40eef81',
}
for path, expected in extras.items():
    read_checked(path, expected)
tree = ast.parse(source, filename=str(SOURCE))
anchor_node = next(n.value for n in tree.body if isinstance(n, ast.Assign)
                   and any(isinstance(t, ast.Name) and t.id == 'FAILURE_ANCHORS' for t in n.targets))
anchors = ast.literal_eval(anchor_node)
assert len(anchors) == 12
launch = CLOUD/'evidence/native-conagua-default-actual-launch-v1'
output = Path('/workspace/.proof-native/native-core-attempts/conagua-default-v1')
attempt = Path('/workspace/.proof-native/native-core-jobs-v1/conagua/20261204T062720-214457ab7b844ec0a7f93e59cbbafd99')
paths = {
    'outer_collection': launch/'outer-session-collection.json',
    'outer_outcome': launch/'outer-outcome.json',
    'preflight': launch/'preflight.json',
    'group_absence': launch/'post-terminal-group-absence.json',
    'root_failure_observation': CLOUD/'evidence/native-conagua-default-failure-v1/root-failure-observation.json',
    'receipt': attempt/'receipt.json', 'phase': output/'phase.json',
    'artifacts': output/'artifacts.json', 'build_log': output/'build.log',
    'freshness_log': output/'freshness.log', 'worker_command_log': attempt/'command.log',
    'outer_log': Path('/workspace/.proof-native/cloud-bootstrap/native-conagua-default-v1.log'),
}
assert set(paths) == set(anchors)
metadata = {k: json.loads(read_checked(paths[k], anchors[k])) for k in
            ('outer_collection', 'outer_outcome', 'preflight', 'group_absence', 'root_failure_observation')}
receipt_snapshot = CLOUD/'evidence/native-conagua-default-failure-v1/receipt.json'
receipt = json.loads(read_checked(receipt_snapshot, anchors['receipt']))
assert receipt['status'] == 'command_failed' and receipt['exit_code'] == 1 and 'outputs' not in receipt
assert 'final-memory.json' not in receipt['evidence_files']
assert metadata['outer_collection']['tool_result']['exit_code'] == 1
assert json.loads(metadata['outer_collection']['tool_result']['output']) == metadata['outer_outcome']
assert metadata['outer_outcome']['outer_exit_code'] == 1
assert metadata['outer_outcome']['outer_log'] == str(paths['outer_log'])
assert metadata['group_absence']['receipt'] == {'path': str(paths['receipt']), 'sha256': anchors['receipt']}
assert metadata['group_absence']['members'] == [] and metadata['group_absence']['errors'] == []
diagnosis = metadata['root_failure_observation']
assert diagnosis['receipt_path'] == str(paths['receipt'])
assert all(diagnosis[k] is False for k in FLAGS)
for key in ('receipt', 'phase', 'artifacts', 'build_log', 'freshness_log', 'worker_command_log'):
    assert diagnosis['references'][str(paths[key])]['sha256'] == anchors[key]
request = {
    'schema': 'native_conagua_failed_attempt_preservation_request_v4',
    'authorization': 'root_authorized_readonly_failed_attempt_after_collected_exit1_and_group_absence',
    'preserver_sha256': SOURCE_SHA,
    'references': {key: {'path': str(paths[key]), 'sha256': anchors[key]} for key in sorted(paths)},
    'extra_controls': extras,
    'output_directory': str(DESTINATION), **FLAGS,
}
request_sha = save(REQUEST, request)
guard = '''import sys, os, hashlib
from pathlib import Path
if not sys.flags.isolated or not sys.flags.ignore_environment or not sys.flags.no_user_site or sys.flags.optimize != 0 or not sys.dont_write_bytecode:
    raise RuntimeError("isolated unoptimized Python with bytecode disabled required")
expected_python = %r
expected_python_sha = %r
actual_python = Path(sys.executable).resolve(strict=True)
if str(actual_python) != expected_python or hashlib.sha256(actual_python.read_bytes()).hexdigest() != expected_python_sha:
    raise RuntimeError("reviewed Python interpreter changed")
for name, value in os.environ.items():
    if value and (name in ("COQPATH", "ROCQPATH", "OCAMLPARAM", "OCAMLRUNPARAM", "GLIBC_TUNABLES", "PYTHONOPTIMIZE") or name.startswith(("LD_", "DYLD_"))):
        raise RuntimeError("unsupported active launch override: " + name)
allowed = %r
if len(sys.argv) < 3 or sys.argv[1] not in allowed or sys.argv[2] != allowed[sys.argv[1]]:
    raise RuntimeError("exact reviewed script and digest required")
script = Path(sys.argv[1])
if script.resolve(strict=True) != script:
    raise RuntimeError("reviewed script path changed")
raw = script.read_bytes()
if hashlib.sha256(raw).hexdigest() != sys.argv[2]:
    raise RuntimeError("reviewed script bytes changed")
sys.argv = [str(script), *sys.argv[3:]]
namespace = {"__name__": "__main__", "__file__": str(script), "__package__": None, "__spec__": None}
exec(compile(raw, str(script), "exec", dont_inherit=True, optimize=0), namespace)
''' % (PYTHON, PYTHON_SHA, {str(RUNNER): RUNNER_SHA, str(SOURCE): SOURCE_SHA})
guard_sha = write_new(GUARD, guard.encode())
ast.parse(guard, filename=str(GUARD))  # No guard execution or imports.
inputs = {str(RUNNER): RUNNER_SHA, str(SOURCE): SOURCE_SHA,
          str(REQUEST): request_sha, str(GUARD): guard_sha, PYTHON: PYTHON_SHA, **extras}
child = [PYTHON, '-I', '-B', '-c', guard, str(SOURCE), SOURCE_SHA,
         '--specification', str(REQUEST), '--specification-sha256', request_sha]
outputs = [str(DESTINATION/name) for name in
           ('inventory-before.json', 'preservation-scope.json', 'inventory-after.json', 'archive-manifest.json')]
command = [PYTHON, '-I', '-B', '-c', guard, str(RUNNER), RUNNER_SHA,
           '--cwd', str(ROOT), '--evidence', '/workspace/.proof-native/native-conagua-failure-preservation-jobs-v4',
           '--timeout', '3600', '--rss-gib', '2', '--reserve-gib', '7',
           '--lock', '/workspace/.proof-linux/proof.lock']
for name in sorted([*inputs, str(CANDIDATE)]):
    command.extend(['--input', name])
for name in outputs:
    command.extend(['--output', name])
command.extend(['--', *child])
candidate = {
    'schema': 'native_conagua_failed_attempt_preservation_launch_candidate_v4',
    'status': 'source_candidate_not_authorized_or_launched',
    'request': {'path': str(REQUEST), 'sha256': request_sha},
    'guard': {'path': str(GUARD), 'sha256': guard_sha},
    'command_argv': command, 'child_command_argv': child,
    'command_inputs_sha256': inputs,
    'self_input_binding': 'Candidate is an --input; exact self SHA must be pinned by the subsequent independent/root review and future outer wrapper, avoiding a self-hash cycle.',
    'expected_outputs': outputs,
    'output_directory': str(DESTINATION),
    'runner_evidence_root': '/workspace/.proof-native/native-conagua-failure-preservation-jobs-v4',
    'shared_lock': '/workspace/.proof-linux/proof.lock',
    'resource_policy': {'rss_cap_bytes': 2*1024**3, 'timeout_seconds': 3600,
                        'reserve_bytes': 7*1024**3, 'minimum_headroom_bytes': 9*1024**3,
                        'minimum_disk_free_bytes': 16*1024**3,
                        'sampling_seconds': 0.1,
                        'sampling_is_not_a_hard_allocation_reservation': True},
    'launch_prerequisites': [
        'Independent and root review of these exact request/candidate/guard/assertion bytes.',
        'Separate future root wrapper pins the latest serial predecessor, its actually collected terminal outcome, and matching raw process-group absence; refresh for every later serial job.',
        'Do not treat the old native attempt group-absence record as current serial queue clearance.',
        'Fresh root path/real-ancestry/alias/no-overlap checks, absent fixed output directory and fresh outer evidence/log paths; do not resume or overwrite an incomplete attempt.',
        'Fresh conservative visible cgroup/host headroom at least 9 GiB and destination filesystem available disk at least 16 GiB, no speculative cache reclaim.',
        'Future root wrapper verifies all command input pins plus candidate and review pins and activates this otherwise inert request.',
        'Unchanged linux_job acquires the sole shared nonblocking lock and independently admits 2 GiB cap plus 7 GiB reserve before starting the child.',
        'Preserve and collect actual runner/outer exit, raw logs, outcome and matching post-terminal absence; audit complete retained archive/parts before any preservation-complete assertion.',
    ],
    'scheduling_observation': {
        'source': 'Parent task instruction only, not process/session inspection by preparer.',
        'prefix_preparation_session_id': 28530,
        'parent_reported_running_when_task_assigned': True,
        'exit_collected_by_preparer': False,
        'latest_serial_predecessor_binding': 'Deferred exclusively to future root wrapper; no predecessor outcome assumed.',
    },
    'lock_scope': {
        'outer_linux_job_acquires_shared_lock': True,
        'preserver_acquires_lock': False, 'preserver_starts_inner_jobs': False,
        'manifest_proof_lock_acquired_false_means': 'The preserver itself never acquires a proof lock. The separate outer linux_job holds the shared lock for this archival job and releases only after its own cleanup and receipt publication.',
    },
    'failed_native_contract': {
        'original_outer_exit_code': 1, 'original_runner_status': 'command_failed',
        'original_phase_error': 'RuntimeError: Compiler reported an admitted declaration',
        'original_receipt_has_outputs': False, 'original_receipt_has_final_memory': False,
        'original_child_build_freshness_exit_codes': [0, 0],
        'new_archival_runner_success_does_not_change_original_failure': True,
        'original_runner_receipt_rewritten': False,
        'successful_native_audit_requested': False,
    },
    'source_only_observations': {
        'request_authorization_literal': 'Required inert request-format literal, not actual execution authorization; the separate future root wrapper is the activation gate.',
        'exact_twelve_failure_anchors': True, 'extra_controls_count': len(extras),
        'metadata_binding_reads': [str(paths[k]) for k in metadata] + [str(receipt_snapshot)],
        'native_tree_or_payload_hashed': False, 'native_tree_walked': False,
        'current_prefix_or_installed_python_read': False, 'process_table_read': False,
        'actual_destination_absence_checked': False, 'actual_resource_admission_performed': False,
        'actual_request_executed': False, 'actual_archive_created': False,
        'proof_job_or_lock_invoked': False,
    },
    'actual_execution_authorized': False, 'actual_preservation_invoked': False, **FLAGS,
}
candidate_sha = save(CANDIDATE, candidate)
# Recheck exactly the small source/metadata inputs previously read, never dereference runtime anchors.
for path, expected in dict(checked).items():
    read_checked(path, expected)
preparation = {
    'schema': 'native_conagua_failure_preservation_request_source_preparation_v4',
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'request': {'path': str(REQUEST), 'sha256': request_sha},
    'candidate': {'path': str(CANDIDATE), 'sha256': candidate_sha},
    'guard': {'path': str(GUARD), 'sha256': guard_sha},
    'checked_files': checked, 'finite_checked_file_count': len(checked),
    'failure_references_bound_from_frozen_source_not_rehashed_as_live_payloads': 12,
    'actual_execution_authorized': False, 'actual_preservation_invoked': False,
    'native_tree_walked_or_artifact_payload_hashed': False,
    'current_prefix_or_installed_python_read': False, 'process_table_read': False,
    'proof_job_or_lock_invoked': False, **FLAGS,
}
preparation_sha = save(HERE/'source-preparation.json', preparation)
print(json.dumps({'request': request_sha, 'candidate': candidate_sha, 'guard': guard_sha,
                  'preparation': preparation_sha, 'checked_source_metadata_files': len(checked)}, sort_keys=True))
