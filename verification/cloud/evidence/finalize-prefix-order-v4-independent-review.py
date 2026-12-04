#!/usr/bin/env python3
"""Finalize repository-only independent source review; no proof execution."""
import datetime
import hashlib
import json
from pathlib import Path

REPO = Path('/workspace/conleche-to-hol-rocq')
CLOUD = REPO / 'verification/cloud'
AUTHOR = CLOUD / 'evidence/failed-main-prefix-candidate-v4'
OUT = CLOUD / 'evidence/failed-main-prefix-v4-independent-source'
checked = {}
def bind(path, digest=None, size=None):
    path = Path(path)
    assert path.is_absolute() and path.is_relative_to(REPO), str(path)
    data = path.read_bytes()
    actual = hashlib.sha256(data).hexdigest()
    assert digest is None or actual == digest, str(path)
    assert size is None or len(data) == size, str(path)
    if str(path) in checked:
        assert checked[str(path)] == actual, str(path)
    checked[str(path)] = actual
    return data
def doc(path, digest=None):
    return json.loads(bind(path, digest))

candidate_path = CLOUD / 'failed-main-prefix-candidate-v4.json'
candidate = doc(candidate_path, 'df96e8ca2fbc84e16008ecee46c70f8d2780c50d13c4038e768c757aa7a2b586')
freeze = doc(AUTHOR / 'source-freeze.json', '2d191f4ecbd68e4b47f6d84a2093d176fe67edd5b00f05c82e99f6e2299d5b43')
manifest = doc(AUTHOR / 'manifest.json', 'a67de7d93e0af56d131a237ec3d39732d207822320ee733e9c72c5cafa3388df')
validation = doc(AUTHOR / 'pure-validation.json', '14529393a3dbcd3772f3b7f2bc4b7c056333e4a15e194a68170009ea2c947a5a')
assert manifest['source_freeze_sha256'] == checked[str(AUTHOR / 'source-freeze.json')]
assert freeze['candidate'] == {'path': str(candidate_path), 'sha256': checked[str(candidate_path)]}
assert freeze['pure_validation_sha256'] == checked[str(AUTHOR / 'pure-validation.json')]
for path, row in manifest['files'].items():
    bind(path, row['sha256'], row['bytes'])
for key in ['sources', 'tests', 'old_controls']:
    for name, digest in freeze[key].items():
        bind(CLOUD / name, digest)
for path, digest in freeze['retained_order_fixture_inputs'].items():
    bind(path, digest)
for key in ['scope_document', 'source_delta', 'pure_validation']:
    bind(candidate[key]['path'], candidate[key]['sha256'])
assert candidate['source_sha256'] == freeze['sources'] == validation['source_sha256']
assert validation['test_sha256'] == freeze['tests']
assert validation['old_files_unchanged'] == freeze['old_controls']
assert candidate['fresh_generation_required'] and not candidate['historical_plan_modified']
for key in ['actual_preparation_authorization', 'actual_execution_authorization', 'actual_job_started',
            'actual_failed_generation_resumable', 'actual_failed_generation_is_origin',
            'original_issuer_consumer_modified']:
    assert candidate[key] is False
for key in ['actual_build', 'actual_kernel_receipt', 'actual_new_sorted_order', 'actual_result']:
    assert candidate[key] is None
assert candidate['inherited_origin_schema'] == 'rocq_failed_main_prefix_origin_v2'
assert candidate['resources_unchanged'] == {'coqdep_rss_bytes': 2**30, 'coqdep_seconds': 120,
    'kernel_rss_bytes': 16 * 2**30, 'kernel_seconds': 3600, 'reserve_bytes': 7 * 2**30}
assert validation['all_passed']
assert (validation['inherited_tests'], validation['inherited_declared_method_definitions'],
        validation['inherited_generated_methods'], validation['additional_order_tests']) == (119, 96, 23, 6)
terminal = doc(AUTHOR / 'pure-suite-terminal-collections.json')
for key, expected_session, expected_count in [('inherited',31970,119),('ordering',37505,6)]:
    row = terminal[key]
    assert row['session_id'] == expected_session and row['reported_test_count'] == expected_count
    assert row['tool_result']['exit_code'] == 0
for name, digest in validation['logs'].items():
    log = bind(AUTHOR / name, digest).decode()
    expected = 119 if name.startswith('inherited') else 6
    assert f'Ran {expected} tests in ' in log and log.rstrip().endswith('OK')
for obj in (candidate,freeze,manifest,validation,terminal):
    for flag in ['proof_acceptance','usable_as_origin','full_port_complete']:
        assert obj[flag] is False

static = doc(OUT / 'static-report.json', '98f22e0df348611007ea71efed51ee519893b76797f0e39d67038f145c97199b')
for path, digest in {**static['checked_files'], **static['snapshots']}.items():
    bind(path, digest)
assert sum(len(row['unchanged_definitions']) for row in static['ast_comparisons']) == 43
collections = doc(OUT / 'tool-collections.json')
assert collections['static']['exit_code'] == 0
assert collections['tests']['session_id'] == 53630
assert collections['tests']['terminal']['exit_code'] == 0 and collections['tests']['passed'] == 4
independent_log = bind(CLOUD / 'evidence/prefix-order-v4-independent-tests-attempt01.log').decode()
assert 'Ran 4 tests in 55.398s' in independent_log and independent_log.rstrip().endswith('OK')
for path in [CLOUD / 'evidence/review-prefix-order-v4-independent-tests.py',
             CLOUD / 'evidence/review-prefix-order-v4-independent-source.py',
             CLOUD / 'FAILED_MAIN_PREFIX_V4_INDEPENDENT_SOURCE_REVIEW.md', Path(__file__)]:
    bind(path)
for path, digest in list(checked.items()):
    bind(path, digest)

report = {
    'schema': 'failed_main_prefix_v4_independent_source_review_v1',
    'status': 'source_review_passed_pending_root_disposition_and_fresh_launch_review',
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'blocking_findings': [], 'checked_files': checked, 'checked_file_count': len(checked),
    'author_candidate_sha256': checked[str(candidate_path)],
    'author_source_freeze_sha256': checked[str(AUTHOR / 'source-freeze.json')],
    'author_manifest_sha256': checked[str(AUTHOR / 'manifest.json')],
    'source_sha256': freeze['sources'],
    'semantic_changes_only': ['common.verify_commands', 'producer.execute', 'completed_auditor.verify_completed'],
    'unchanged_definitions_after_explicit_identity_normalization': 43,
    'historical_boundary_plan_targets_lineage_and_command_order_preserved': True,
    'strict_sort_token_uniqueness_exact_membership_and_dependency_gates_preserved': True,
    'observed_order_bound_to_raw_receipt_log_and_reconstructed_twice_by_auditor': True,
    'authoritative_adjacency_and_recursive_kernel_still_mandatory': True,
    'resource_runtime_archive_snapshot_and_false_flag_predicates_preserved': True,
    'old_sources_preserved': True, 'fresh_generation_required': True,
    'original_origin_schema_v2_retained': True,
    'author_tests': {'inherited': 119, 'declared_methods': 96, 'generated_methods': 23,
                     'additional_ordering': 6, 'both_terminal_exit_codes': 0,
                     'session_ids': [31970,37505], 'retained_plan_modules':1713,
                     'retained_plan_edges':19485, 'old_fixture_or_invocation_failures_preserved':True},
    'independent_tests': {'passed':4,'session_id':53630,'terminal_exit_code':0,
        'cases':['bad sort keeps null and stops before adjacency',
                 'failed adjacency retains parsed order and stops before kernel',
                 'producer rejects observed/replayed order disagreement',
                 'completed auditor rejects second-replay order disagreement']},
    'review_scope': 'Repository source, frozen retained metadata, AST comparison, and blocked temporary synthetic fixtures only.',
    'actual_generations_toolchains_archives_or_live_processes_read': False,
    'candidate_source_edited_by_reviewer': False,
    'actual_jobs_launched_by_reviewer': 0,
    'actual_preparation_authorized': False, 'actual_execution_authorized': False,
    'new_kernel_certificate': False, 'future_origin_consumer_authorized': False,
    'proof_acceptance': False, 'usable_as_origin': False, 'full_port_complete': False,
}
report_path = CLOUD / 'failed-main-prefix-independent-source-review-v4.json'
with report_path.open('x') as stream:
    json.dump(report, stream, sort_keys=True, indent=2)
    stream.write('\n')
final_files = dict(checked)
final_files[str(report_path)] = hashlib.sha256(report_path.read_bytes()).hexdigest()
with (OUT / 'manifest.json').open('x') as stream:
    json.dump({'schema':'failed_main_prefix_v4_independent_source_manifest_v1',
        'files':final_files,'actual_execution_authorized':False,'proof_acceptance':False,
        'usable_as_origin':False,'full_port_complete':False}, stream, sort_keys=True, indent=2)
    stream.write('\n')
print(json.dumps({'status':report['status'],'report':str(report_path),
    'report_sha256':final_files[str(report_path)],
    'manifest_sha256':hashlib.sha256((OUT/'manifest.json').read_bytes()).hexdigest(),
    'checked_file_count':len(checked),'blocking_findings':[]}))
