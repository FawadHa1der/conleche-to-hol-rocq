"""Freeze a retained-source-only route review; no runtime or provider reads."""
from pathlib import Path
import hashlib
import json
import os
import sys

ROOT = Path('/workspace/conleche-to-hol-rocq')
C = ROOT / 'verification/cloud'
OUT = C / 'evidence/native-explicit-theorem-output-route-independent-v3'
REPORT = C / 'native-explicit-theorem-output-route-independent-source-review-v3.json'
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
            raise RuntimeError('outside repository-only freeze')
    if event.startswith(('subprocess.', 'socket.')) or event in ('os.system', 'os.fork', 'os.posix_spawn'):
        blocked.append({'event': event})
        raise RuntimeError('process/network forbidden')


sys.addaudithook(guard)


def bind(path, expected=None, size=None):
    path = Path(path)
    if not path.is_absolute():
        path = ROOT / path
    assert path.is_relative_to(ROOT) and path.resolve() == path
    raw = path.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    assert expected is None or sha == expected, str(path)
    assert size is None or len(raw) == size, str(path)
    pins[str(path)] = {'bytes': len(raw), 'sha256': sha}
    return raw


def read(path):
    return json.loads(bind(path))


def ref(path):
    bind(path)
    return {'path': str(path), 'sha256': pins[str(path)]['sha256']}


def save(path, value):
    raw = (json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + '\n').encode()
    with path.open('xb') as file:
        file.write(raw)
    assert path.read_bytes() == raw
    return hashlib.sha256(raw).hexdigest()


checked = read(OUT / 'checked-inputs.json')
assert checked['count'] == len(checked['files']) == 45
assert checked['all_author36_inputs_rehashed'] is True
assert checked['all25_anchors_reconstructed'] is True
assert checked['prohibited_access_attempts'] == []
for path, record in checked['files'].items():
    bind(path, record['sha256'], record['bytes'])
for name in ('prior-coercion-independent-reproduction.json', 'prior-coercion-collected-recheck.json'):
    supplement = read(OUT / name)
    for path, record in supplement['checked_files'].items():
        bind(path, record['sha256'], record['bytes'])
    assert len(supplement['cases']) == 2 and all(case['passed'] for case in supplement['cases'])
assert supplement['prohibited_access_attempts'] == []
for version in (2, 3):
    directory = C / f'evidence/native-explicit-theorem-output-route-independent-v{version}'
    for path in sorted(directory.iterdir()):
        assert path.is_file()
        bind(path)
    bind(C / f'evidence/review-native-output-route-independent-v{version}.py')
bind(C / 'evidence/recheck-native-output-route-coercion-independent-v3.py')
bind(Path(__file__))
narrative = C / 'NATIVE_EXPLICIT_THEOREM_OUTPUT_ROUTE_INDEPENDENT_REVIEW_V3.md'
bind(narrative)

author = read(OUT / 'author-pure-replay.json')
assert author['exact_author_output_reproduced'] is True
assert len(author['cases']) == 34 and all(case['passed'] for case in author['cases'])
assert len(author['models']) == 8
for model in author['models']:
    expected = model['channel'] == 'stderr' and not model['top_isolateStderr'] and not model['nested_isolateStderr']
    assert model['source_model_reaches_inherited_stream'] is expected
independent = read(OUT / 'independent-results.json')
assert independent['total'] == independent['passed'] == len(independent['cases']) == 88
assert all(case['passed'] for case in independent['cases'])
assert independent['Boolean_paths_checked'] == 37
spans = read(OUT / 'additional-source-spans.json')
assert len(spans) == 4
for span in spans:
    source = bind(span['path'], span['sha256']).decode()
    excerpt = ''.join(source.splitlines(keepends=True)[span['start_line']-1:span['end_line']])
    assert excerpt == span['excerpt']
    assert hashlib.sha256(excerpt.encode()).hexdigest() == span['excerpt_sha256']
for name, chunk in (('exact-tool-collection.json', '4537bc'),
                    ('coercion-recheck-exact-tool-collection.json', 'b3606d')):
    collection = read(OUT / name)
    assert collection['tool'] == 'exec_command'
    assert collection['tool_result']['exit_code'] == 0
    assert collection['tool_result']['chunk_id'] == chunk
failure = read(C / 'evidence/native-explicit-theorem-output-route-independent-v2/exact-failed-tool-collection.json')
assert failure['tool_result']['exit_code'] == 1

candidate_path = C / 'native-explicit-theorem-output-route-source-v2.json'
candidate = json.loads(bind(candidate_path,
    '00dc37328f8092bae636a99e7241c2c9cf08e9e63703e70be5673587825c55d2'))
author_manifest_path = C / 'evidence/native-explicit-theorem-output-route-source-v2/manifest.json'
bind(author_manifest_path, '7c38cc22821e529609671e9d9808678075ce1a05738c48ec9ece642960b5aee6')
assert candidate['source_owner_count'] == 12
assert all(value is None for value in candidate['all_actual_bindings'].values())
assert candidate['full_port_complete'] is False and candidate['implementation_authorized'] is False

report = {
    'schema': 'native_explicit_theorem_output_route_independent_source_review_v3',
    'source_design_review_passed': True, 'blocking_findings_within_source_design_scope': [],
    'scope': 'Retained source, pure proposal predicates and finite isolation models only; no implementation or runtime acceptance.',
    'candidate': ref(candidate_path), 'author_manifest': ref(author_manifest_path),
    'narrative': ref(narrative),
    'author_input_pins_rehashed': 36, 'author_source_anchors_reconstructed': 25,
    'distinct_files_in_author_anchors': 11, 'author_retained_source_owner_census': 12,
    'additional_reviewer_source_spans': 4,
    'source_span_supplement': ref(OUT / 'additional-source-spans.json'),
    'author_proposal_cases': 34, 'author_isolation_models': 8,
    'independent_boundary_and_model_cases': 88, 'historical_coercion_cases': 2,
    'total_cases': 132, 'all_cases_passed': True,
    'pure_author_replay': ref(OUT / 'author-pure-replay.json'),
    'independent_results': ref(OUT / 'independent-results.json'),
    'historical_counterexample_recheck': ref(OUT / 'prior-coercion-collected-recheck.json'),
    'exact_main_collection': ref(OUT / 'exact-tool-collection.json'),
    'exact_counterexample_collection': ref(OUT / 'coercion-recheck-exact-tool-collection.json'),
    'V1_numeric0_vs_false_checker_failure_preserved_and_reproduced': True,
    'reviewer_V2_source_owner_count_error_preserved': True,
    'inline_counterexample_result_preserved_without_invented_terminal': True,
    'both_wrapper_option_values_must_be_false': True,
    'bare_CLI_option_name_checked': 'stderrAsMessages',
    'CLI_overrides_merge_after_parse_checked': True,
    'effective_check_before_write_is_necessary_not_complete_wrapper_context_proof': True,
    'raw_stdout_route_not_established': True,
    'current_Lean_stderr_to_OS_collector_correspondence_established': False,
    'separate_versioned_raw_run_contract_ACK_and_consumer_required': True,
    'silent_stream_swap_filtering_or_M1_relabelled_ACK_allowed': False,
    'whole_stderr_empty_stdout_flush_plus_both_EOF_and_terminal_required': True,
    'JSON_diagnostic_route_not_selected_not_proved_inherently_lossy': True,
    'all_actual_bindings': dict(candidate['all_actual_bindings']),
    'remaining_obligations': [
        'Complete reviewed emitter source and successor consumer/collector implementation.',
        'Compiled Lean codec known-answer and roundtrip checks; all ten compiled gates.',
        'Both actual wrapper options, surrounding source scope and effective pre-write guard.',
        'Current provider identity and independent environment/run-contract suppliers.',
        'Initializer/protected-tree checks and Lean-stream to external OS-capture correspondence.',
        'Fixed reviewed resource bounds and serial resource admission.',
        'Complete original streams, raw byte identities, EOF, exit and explicit terminal collection.',
        'Final independent structural, recursive-kernel, correspondence and compiled-trust audits.',
    ],
    'actual_Lean_compiler_kernel_or_collector_execution': False,
    'actual_environment_provider_prefix_process_resource_lock_archive_reads': False,
    'new_source_acquisition': False, 'source_candidates_or_M1_changed': False,
    'successful_pure_check_prohibited_access_attempts': [],
    'emitter_or_successor_implemented_by_this_review': False,
    'implementation_authorized': False, 'execution_authorization': False,
    'actual_audit_accepted': False, 'original_D_satisfied': False,
    'runtime_acceptance': False, 'resource_acceptance': False,
    'proof_acceptance': False, 'full_port_complete': False,
}
report['checked_files'] = dict(pins)
report['checked_repository_files'] = len(pins)
assert not blocked
report_sha = save(REPORT, report)
bind(REPORT, report_sha)
for path, record in list(pins.items()):
    bind(path, record['sha256'], record['bytes'])
manifest_sha = save(MANIFEST, {
    'schema': 'native_output_route_independent_review_manifest_v3',
    'files': pins, 'file_count': len(pins),
    'actual_Lean_or_collector_execution': False,
    'execution_authorization': False, 'proof_acceptance': False,
    'full_port_complete': False,
})
freeze_sha = save(FREEZE, {
    'schema': 'native_output_route_independent_review_freeze_v3',
    'report': {'path': str(REPORT), 'sha256': report_sha},
    'manifest': {'path': str(MANIFEST), 'sha256': manifest_sha},
    'candidate_sources_unchanged': True,
    'actual_Lean_or_collector_execution': False,
    'implementation_authorized': False, 'execution_authorization': False,
    'proof_acceptance': False, 'full_port_complete': False,
})
assert not blocked
print(json.dumps({'report': report_sha, 'manifest': manifest_sha, 'freeze': freeze_sha,
                  'manifest_files': len(pins), 'total_cases': 132}), flush=True)
