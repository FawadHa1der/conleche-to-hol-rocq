"""Freeze repository-only independent review. Hash retained bytes; no runtime reads."""
from pathlib import Path
import hashlib
import json

ROOT = Path('/workspace/conleche-to-hol-rocq')
C = ROOT / 'verification/cloud'
OUT = C / 'evidence/native-explicit-theorem-bindings-codec-independent-v3'
pins = {}


def bind(path, expected=None, size=None):
    p = Path(path)
    if not p.is_absolute():
        p = ROOT / p
    assert p.is_relative_to(ROOT) and p.resolve() == p
    b = p.read_bytes()
    sha = hashlib.sha256(b).hexdigest()
    assert expected is None or sha == expected, str(p)
    assert size is None or len(b) == size, str(p)
    pins[str(p)] = {'bytes': len(b), 'sha256': sha}
    return b


def read(path):
    return json.loads(bind(path))


def ref(path):
    p = Path(path)
    bind(p)
    return {'path': str(p), 'sha256': pins[str(p)]['sha256']}


def save(path, value):
    raw = (json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + '\n').encode()
    with Path(path).open('xb') as f:
        f.write(raw)
    assert Path(path).read_bytes() == raw
    return hashlib.sha256(raw).hexdigest()


checked = read(OUT / 'checked-inputs.json')
assert checked['count'] == len(checked['files']) == 3403
assert checked['prohibited_access_attempts'] == []
for path, row in checked['files'].items():
    bind(path, row['sha256'], row['bytes'])
api = read(OUT / 'source-api-supplement.json')
for path, row in api['checked_files'].items():
    bind(path, row['sha256'], row['bytes'])
for generation in (1, 2, 3):
    directory = C / f'evidence/native-explicit-theorem-bindings-codec-independent-v{generation}'
    for p in sorted(directory.iterdir()):
        assert p.is_file(), str(p)
        bind(p)
for generation in (2, 3):
    bind(C / f'evidence/review-native-bindings-codec-recovery-v{generation}.py')
bind(Path(__file__))
cases = read(OUT / 'independent-results.json')
assert cases['total'] == cases['passed'] == 142 and all(x['passed'] for x in cases['cases'])
for name, count in [('bindings-author-rerun.json', 239), ('codec-author-rerun.json', 342)]:
    record = read(OUT / name)
    assert record['total'] == record['passed'] == count and all(x['passed'] for x in record['cases'])
collection = read(OUT / 'exact-tool-collection.json')
assert collection['start']['tool_result']['session_id'] == 40721
assert collection['terminal']['tool'] == 'write_stdin'
assert collection['terminal']['arguments']['session_id'] == 40721
assert collection['terminal']['tool_result']['exit_code'] == 0
assert collection['terminal']['tool_result']['chunk_id'] == '2c54a7'
binding_candidate = C / 'native-explicit-theorem-emitter-bindings-source-v1.json'
codec_candidate = C / 'native-explicit-theorem-codec-source-v1.json'
bind(binding_candidate, '9ecde3f418e832ebcc3ae360e8f4ddbd9fab6547c17f6da8f7596e734c069964')
bind(codec_candidate, '2ccc08ad6d3707aef3174f50ac6c8747fbd0016bf0cb9553c624fedee97a13d5')
narrative = C / 'NATIVE_EXPLICIT_THEOREM_BINDINGS_CODEC_INDEPENDENT_REVIEW_V3.md'
bind(narrative)
report = {
    'schema': 'native_explicit_theorem_bindings_codec_independent_source_review_v3',
    'source_review_passed': True, 'blocking_findings': [],
    'scope': 'Uncompiled helper source, retained-owner APIs and Python model consistency; no actual Lean or transport acceptance.',
    'binding_candidate': ref(binding_candidate), 'codec_candidate': ref(codec_candidate),
    'narrative': ref(narrative), 'source_lines_read': 369,
    'checked_files': dict(pins), 'checked_repository_files': len(pins),
    'prior_interrupted_results_preserved_without_inferred_exit': True,
    'recovery_V2_hook_preload_failure_preserved': True,
    'exact_successful_collection': ref(OUT / 'exact-tool-collection.json'),
    'author_binding_cases': 239, 'author_codec_cases': 342,
    'independent_source_model_cases': 142, 'total_cases': 723, 'all_cases_passed': True,
    'independent_results': ref(OUT / 'independent-results.json'),
    'owner_source_spans': ref(OUT / 'owner-source-spans.json'),
    'supplementary_owner_API_spans': ref(OUT / 'source-api-supplement.json'),
    'exact7_name_channel_no_defaults_or_environment_enumeration': True,
    'echoed_digest_bindings_not_emitter_observations': True,
    'canonical_JSON_scalar_order_escapes_arrays_and_number_rejection_checked': True,
    'SHA256_constants_rounds_modular_words_padding_endian_and_hex_source_checked': True,
    'all8_ConstantInfo_variants_and_all_raw_constructor_fields_checked': True,
    'operand_order_and_record_projection_mutations_checked': True,
    'MData_duplicates_and_order_retained': True,
    'compiled_Lean_known_answer_and_roundtrip_checks_still_required': True,
    'source_array_bounds_calculation_not_Lean_proof': True,
    'partial_traversal_termination_resource_and_runtime_trust_open': True,
    'complete_import_visibility_or_provider_authentication_established': False,
    'full_emitter_or_raw_transport_route_established': False,
    'actual_environment_values_read': False,
    'actual_Lean_compiler_kernel_invoked': False,
    'actual_prefix_provider_artifact_process_archive_lock_reads': False,
    'successful_pure_run_prohibited_access_attempts': [],
    'candidate_alias_imports_or_M1_grammar_changed': False,
    'actual_sourceAuditComplete_observed': False,
    'actual_audit_accepted': False, 'original_D_satisfied': False,
    'execution_authorization': False, 'runtime_acceptance': False,
    'resource_acceptance': False, 'proof_acceptance': False,
    'full_port_complete': False}
report_path = C / 'native-explicit-theorem-bindings-codec-independent-source-review-v3.json'
report_sha = save(report_path, report)
bind(report_path, report_sha)
for path, row in list(pins.items()):
    bind(path, row['sha256'], row['bytes'])
manifest_path = OUT / 'manifest.json'
manifest_sha = save(manifest_path, {
    'schema': 'native_bindings_codec_independent_review_manifest_v3',
    'files': pins, 'file_count': len(pins), 'actual_Lean_execution': False,
    'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False})
freeze_sha = save(OUT / 'review-freeze.json', {
    'schema': 'native_bindings_codec_independent_review_freeze_v3',
    'report': {'path': str(report_path), 'sha256': report_sha},
    'manifest': {'path': str(manifest_path), 'sha256': manifest_sha},
    'candidate_sources_unchanged': True, 'actual_Lean_execution': False,
    'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False})
print(json.dumps({'report': report_sha, 'manifest': manifest_sha, 'freeze': freeze_sha,
                  'manifest_files': len(pins), 'total_cases': 723}), flush=True)
