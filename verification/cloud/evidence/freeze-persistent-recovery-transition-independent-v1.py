"""Freeze bounded independent source review, without operational access."""
from pathlib import Path
import hashlib
import json
import os
import sys

ROOT = Path('/workspace/conleche-to-hol-rocq')
C = ROOT / 'verification/cloud'
OUT = C / 'evidence/persistent-string-promotion-recovery-transition-independent-v1'
REPORT = C / 'persistent-string-promotion-recovery-transition-independent-source-review-v1.json'
MANIFEST = OUT / 'manifest.json'
FREEZE = OUT / 'review-freeze.json'
pins = {}
blocked = []


def guard(event, args):
    if event == 'open' and isinstance(args[0], (str, bytes, os.PathLike)):
        path = Path(os.fsdecode(args[0])).absolute()
        mode, flags = args[1] or '', args[2] if len(args) > 2 else 0
        write = any(x in mode for x in 'wax+') or flags & (os.O_WRONLY | os.O_RDWR | os.O_CREAT)
        if not (path in (REPORT, MANIFEST, FREEZE) if write else path.is_relative_to(ROOT)):
            blocked.append({'event': event, 'path': str(path)})
            raise RuntimeError('outside repository source freeze')
    if event.startswith(('subprocess.', 'socket.')) or event in ('os.system', 'os.fork', 'os.posix_spawn'):
        blocked.append({'event': event})
        raise RuntimeError('process/network forbidden')


sys.addaudithook(guard)


def bind(path, sha=None, size=None):
    path = Path(path)
    assert path.is_relative_to(ROOT) and path.resolve() == path
    raw = path.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    assert sha is None or digest == sha, str(path)
    assert size is None or len(raw) == size, str(path)
    pins[str(path)] = {'bytes': len(raw), 'sha256': digest}
    return raw


def read(path):
    return json.loads(bind(path))


def ref(path):
    bind(path)
    return {'path': str(path), 'sha256': pins[str(path)]['sha256']}


def save(path, value):
    raw = (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + '\n').encode()
    with path.open('xb') as file:
        file.write(raw)
    assert path.read_bytes() == raw
    return hashlib.sha256(raw).hexdigest()


checked = read(OUT / 'checked-inputs.json')
assert checked['count'] == len(checked['files']) == 41 and checked['prohibited_access_attempts'] == []
for path, record in checked['files'].items():
    bind(path, record['sha256'], record['bytes'])
for path in sorted(OUT.iterdir()):
    assert path.is_file()
    bind(path)
bind(C / 'evidence/review-persistent-recovery-transition-design-v1.py')
bind(Path(__file__))
narrative = C / 'PERSISTENT_STRING_PROMOTION_RECOVERY_TRANSITION_INDEPENDENT_REVIEW_V1.md'
bind(narrative)
author = read(OUT / 'author-pure-replay.json')
assert author['positives'] == 3 and author['negatives'] == 76
assert len(author['checks']) == 79 and all(row['passed'] for row in author['checks'])
independent = read(OUT / 'independent-pure-tests.json')
assert independent['passed'] == independent['total'] == len(independent['cases']) == 97
assert independent['refusals'] == 93 and independent['consistent_positive_cases'] == 2
assert independent['explicit_authentication_limit_witnesses'] == 2
assert all(row['passed'] for row in independent['cases'])
spans = read(OUT / 'source-spans-checked.json')
assert len(spans['spans']) == 11 and sorted(spans['function_AST_counts'].values()) == [7, 33]
collection = read(OUT / 'exact-tool-collection.json')
assert collection['tool'] == 'exec_command' and collection['tool_result']['exit_code'] == 0
assert collection['tool_result']['chunk_id'] == 'bd76c3'
candidate_path = C / 'persistent-string-promotion-recovery-transition-design-v1.json'
bind(candidate_path, 'd96375f6f54f66fbe0c4eda9d830355d1654a355e939b3ebc656ee02b572db50')
author_dir = C / 'evidence/persistent-string-promotion-recovery-transition-design-v1'
bind(author_dir / 'manifest.json', 'bd255b3a2797240498b0459ede9229fc4e473ae315c3344896711532a76dcdaf')
bind(author_dir / 'freeze.json', '8919cb0a3b97b72185d01af1a1c5b610950346b4a696eeeca292183e2035aa1b')
inert = read(author_dir / 'inert-candidate.json')
assert len(inert['actual_bindings']) == 18 and all(value is None for value in inert['actual_bindings'].values())
failures = read(author_dir / 'recorded-source-tool-results.json')
assert len([row for row in failures['records'] if row['exit_code'] == 1]) == 2

report = {
    'schema': 'persistent_string_promotion_recovery_transition_independent_source_review_v1',
    'source_design_review_passed': True,
    'blocking_findings_within_supplied_authenticated_metadata_model_scope': [],
    'scope': 'Frozen source design and finite consistency model only. No operational V7 implementation, terminal parser, actual auditor result or gate accepted.',
    'candidate': ref(candidate_path), 'author_manifest': ref(author_dir / 'manifest.json'),
    'author_freeze': ref(author_dir / 'freeze.json'), 'narrative': ref(narrative),
    'source_input_count': 24, 'specified_source_spans_reconstructed': 11,
    'unchanged_top_level_outer_function_ASTs': 33, 'unchanged_top_level_guard_function_ASTs': 7,
    'author_positive_cases': 3, 'author_refusal_cases': 76,
    'independent_positive_cases': 2, 'independent_refusal_cases': 93,
    'explicit_model_authentication_limit_witnesses': 2,
    'total_finite_model_checks': 176, 'all_model_checks_passed': True,
    'author_replay': ref(OUT / 'author-pure-replay.json'),
    'independent_results': ref(OUT / 'independent-pure-tests.json'),
    'exact_pure_check_collection': ref(OUT / 'exact-tool-collection.json'),
    'source_spans': ref(OUT / 'source-spans-checked.json'),
    'retained_metadata_checks': ref(OUT / 'retained-metadata-checks.json'),
    'historical_author_harness_and_status_census_failures_preserved': True,
    'initial_inline_harness_exact_command_not_invented': True,
    'all_actual_bindings': dict(inert['actual_bindings']),
    'all18_actual_anchors_null': True,
    'all106_ordered_metadata_rows_and_known8_subset_checked': True,
    'historical124_exact_V6_baseline_and_recovered106_union230_checked': True,
    'all8_old_control_PIDs_and_producer_metadata_retained': True,
    'lost42729_terminal_remains_lost': True,
    'new_auditor_requires_own_explicit_collection_and_root_disposition': True,
    'later_jobs_and_whole_generation_preservation_required_before_fresh_boundary': True,
    'recovery_certificate_confers_compiler_authority': False,
    'recipe694_6675edges_8targets_577reuse_117fresh_unchanged': True,
    'full_resource_contract_and_selected3_source_exceptions_preserved': True,
    'V6_full_validator_execution_or_actual_baseline_replay_performed': False,
    'future_dispatch_validation_not_proved_by_AST_preservation_alone': True,
    'actual_terminal_envelope_compatibility_established': False,
    'existing_V6_whole_output_JSON_parser_assumed_compatible_with_future_wrapper': False,
    'root_terminal_envelope_and_disposition_schemas_required_before_implementation': True,
    'model_descriptor_canonicality_and_report_review_independence_assumed_not_validated': True,
    'remaining_prerequisites': [
        'Root-owned exact completed-auditor terminal/envelope/disposition schemas, independently reviewed.',
        'V7 explicit source-delta and dispatch contract preserving every required V6 validation and the exact recipe.',
        'Separate source clearance and activation of the bounded read-only auditor; own actual explicit collection.',
        'Independent full auditor report verification and root disposition without erasing old transport loss.',
        'Every later actual job and required whole-generation preservation completed and explicitly collected.',
        'Fresh independently verified root serial boundary over all historical/recovered/new leaders and control PIDs.',
        'Actual resource and original-origin preflight plus separate concrete one-shot scheduling gate.',
        'Actual compilation, recursive kernel, correspondence and final audits before proof/full-port acceptance.',
    ],
    'actual_original_receipts_artifacts_or_generated_sources_read': False,
    'actual_binary_provider_process_resource_lock_or_archive_access': False,
    'operational_guard_launcher_or_validator_executed': False,
    'actual_gate_created': False, 'actual_job_started': False,
    'frozen_design_or_V4_V6_sources_changed': False,
    'successful_pure_check_prohibited_access_attempts': [],
    'implementation_authorized': False, 'compilation_authorized': False,
    'execution_authorization': False, 'operational_readiness': False,
    'actual_report_or_serial_boundary_accepted': False,
    'proof_acceptance': False, 'full_port_complete': False,
}
report['checked_files'] = dict(pins)
report['checked_repository_files'] = len(pins)
assert not blocked
report_sha = save(REPORT, report)
bind(REPORT, report_sha)
for path, row in list(pins.items()):
    bind(path, row['sha256'], row['bytes'])
manifest_sha = save(MANIFEST, {
    'schema': 'persistent_recovery_transition_independent_review_manifest_v1',
    'files': pins, 'file_count': len(pins), 'actual_gate_created': False,
    'implementation_authorized': False, 'compilation_authorized': False,
    'proof_acceptance': False, 'full_port_complete': False})
freeze_sha = save(FREEZE, {
    'schema': 'persistent_recovery_transition_independent_review_freeze_v1',
    'report': {'path': str(REPORT), 'sha256': report_sha},
    'manifest': {'path': str(MANIFEST), 'sha256': manifest_sha},
    'candidate_sources_unchanged': True, 'all18_actual_anchors_null': True,
    'actual_terminal_envelope_compatibility_established': False,
    'actual_gate_created': False, 'implementation_authorized': False,
    'compilation_authorized': False, 'proof_acceptance': False, 'full_port_complete': False})
assert not blocked
print(json.dumps({'report': report_sha, 'manifest': manifest_sha, 'freeze': freeze_sha,
                  'manifest_files': len(pins), 'total_finite_model_checks': 176}), flush=True)
