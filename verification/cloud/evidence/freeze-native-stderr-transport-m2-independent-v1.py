"""Freeze retained-source M2 peer review. No runtime or archive payload access."""
from pathlib import Path
import hashlib
import json
import os
import sys

ROOT = Path('/workspace/conleche-to-hol-rocq')
C = ROOT / 'verification/cloud'
OUT = C / 'evidence/native-explicit-theorem-transport-m2-independent-v1'
REPORT = C / 'native-explicit-theorem-transport-m2-independent-source-review-v1.json'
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


def bind(path, sha=None, size=None):
    path = Path(path)
    assert path.is_relative_to(ROOT) and path.resolve() == path
    assert not str(path).endswith(('.tar', '.tar.gz', '.tar.xz', '.tgz', '.zip', '.7z', '.olean', '.so'))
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
    raw = (json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + '\n').encode()
    with path.open('xb') as file:
        file.write(raw)
    assert path.read_bytes() == raw
    return hashlib.sha256(raw).hexdigest()


checked = read(OUT / 'checked-inputs.json')
assert checked['count'] == len(checked['files']) == 3475
assert checked['all3467_author_input_pins_rehashed'] is True and checked['prohibited_access_attempts'] == []
for path, row in checked['files'].items():
    bind(path, row['sha256'], row['bytes'])
for path in sorted(OUT.iterdir()):
    assert path.is_file()
    bind(path)
bind(C / 'evidence/review-native-stderr-transport-m2-v1.py')
bind(Path(__file__))
narrative = C / 'NATIVE_EXPLICIT_THEOREM_TRANSPORT_M2_INDEPENDENT_REVIEW_V1.md'
bind(narrative)
author = read(OUT / 'author-pure-replay.json')
assert author['total'] == author['passed'] == len(author['cases']) == 541 and author['failed'] == []
assert sum(row['detail'] == 'accepted synthetic consistency' for row in author['cases']) == 13
independent = read(OUT / 'independent-test-results.json')
assert independent['total'] == independent['passed'] == len(independent['cases']) == 184
assert independent['refusals'] == 180 and independent['positive_consistency_cases'] == 2
assert independent['authentication_limit_witnesses'] == 2 and all(row['passed'] for row in independent['cases'])
conservation = read(OUT / 'source-conservation-independent.json')
assert len(conservation['helper_AST_sha256']) == 20
assert conservation['exact_diff_reproduced'] is True
replay = read(OUT / 'replay-method.json')
assert replay['test_source_bytes_unchanged'] is True and replay['consumer_source_bytes_unchanged'] is True
assert replay['prohibited_access_attempts'] == []
collection = read(OUT / 'exact-tool-collection.json')
assert collection['start']['tool_result']['session_id'] == 31127
assert collection['start']['tool_result']['chunk_id'] == 'c86a1e'
assert collection['terminal']['tool'] == 'write_stdin'
assert collection['terminal']['arguments']['session_id'] == 31127
assert collection['terminal']['tool_result']['exit_code'] == 0
assert collection['terminal']['tool_result']['chunk_id'] == '8d7b5d'
candidate_path = C / 'native-explicit-theorem-transport-m2-source-v1.json'
candidate = json.loads(bind(candidate_path, 'e0a928076359efc3d34b896301bd3467e99f6042d0790c69a8460859f5facd1e'))
author_dir = C / 'evidence/native-explicit-theorem-transport-m2-source-v1'
bind(author_dir / 'manifest.json', 'eaed55887bcd3954e3241e3f5687eea44a972f1f3f8d3ee463dddce38bd75c8b')
bind(author_dir / 'source-freeze.json', '0d6a9ebb4c713f3dcadfac9da2193781ebba012ee282760aa181b03729aeec11')
terminal_supplement = C / 'evidence/native-explicit-theorem-transport-m2-freeze-terminal-v1.json'
supplement = json.loads(bind(terminal_supplement, 'd7bb4a79789b9cc0487f76382abc4f9d1d1eb1a94cc4ebb16183bfab17807641'))
assert supplement['original_start_response_reproduced'] is False
assert supplement['terminal']['tool_result']['exit_code'] == 0
collector = read(author_dir / 'collector-source-contract.json')
assert len(collector['actual']) == 12 and all(value is None for value in collector['actual'].values())

report = {
    'schema': 'native_explicit_theorem_transport_M2_independent_source_review_v1',
    'source_review_passed': True, 'blocking_findings_within_pure_consistency_scope': [],
    'scope': 'Pure supplied-byte consumer and unimplemented collector source contract. No original terminal, wrapper, supplier, runtime or proof authentication.',
    'candidate': ref(candidate_path), 'author_manifest': ref(author_dir / 'manifest.json'),
    'author_source_freeze': ref(author_dir / 'source-freeze.json'),
    'author_freeze_terminal_supplement': ref(terminal_supplement), 'narrative': ref(narrative),
    'all3467_declared_author_inputs_rehashed': True,
    'unchanged_M1_helper_ASTs': 20,
    'semantic_block_sha256': conservation['semantic_block_sha256'],
    'provider_environment_authority_tail_sha256': conservation['contract_tail_sha256'],
    'exact_M1_M2_diff_reproduced': True,
    'full_constant_root_graph_compiled_view_obligation_footer_block_identical': True,
    'all10_GATES_and_NAT_HEX_imports_unchanged': True,
    'no_M1_call_dynamic_import_or_consumer_IO': True,
    'source_conservation': ref(OUT / 'source-conservation-independent.json'),
    'author_cases': 541, 'author_positive_cases': 13, 'author_refusal_cases': 528,
    'independent_cases': 184, 'independent_refusals': 180,
    'independent_positive_identity_compositions': 2, 'authentication_limit_witnesses': 2,
    'total_finite_cases': 725, 'all_finite_cases_passed': True,
    'author_replay': ref(OUT / 'author-pure-replay.json'),
    'independent_results': ref(OUT / 'independent-test-results.json'),
    'replay_method': ref(OUT / 'replay-method.json'),
    'exact_independent_pure_collection': ref(OUT / 'exact-tool-collection.json'),
    'test_and_consumer_copied_without_source_transformation': True,
    'successful_fixture_prohibited_access_attempts': [],
    'whole_named_stderr_empty_stdout_without_filtering_or_swapping_checked': True,
    'canonical_ACK_and_collection_wire_bytes_and_exact_types_checked': True,
    'ACK_payload_and_collection_ACK_identity_rebinding_attacks_checked': True,
    'both_reported_EOF_complete_nontruncated_and_zero_collected_terminal_checked': True,
    'returned_exact_stdout_stderr_ACK_collection_hashes_checked': True,
    'inner_false_header_does_not_authenticate_outer_wrapper': True,
    'collection_record_is_original_runner_or_tool_terminal': False,
    'original_terminal_and_complete_collector_provenance_authenticated': False,
    'caller_structural_model_and_independent_contract_suppliers_authenticated': False,
    'all_actual_collector_bindings': dict(collector['actual']),
    'all12_actual_collector_bindings_null': True,
    'historical_M1_and_route_failure_bytes_preserved': True,
    'author_freeze_missing_start_response_not_reconstructed': True,
    'new_test_failures': [],
    'compressed_inventory_metadata_rehashed_opaquely_not_decoded': True,
    'actual_Lean_compiler_kernel_or_collector_execution': False,
    'actual_tools_environment_provider_artifact_process_resource_lock_archive_payload_access': False,
    'source_candidates_M1_alias_import_binding_codec_changed': False,
    'process_collector_or_outer_authenticator_implemented': False,
    'remaining_obligations': [
        'Authenticated independent complete environment/provider/authority contract and exact structural-model supplier.',
        'Actual emitter, both effective wrapper options, producer flush and Lean-stderr to OS-capture correspondence.',
        'Bounded concurrent process collector retaining exact original streams, errors, EOF, exit, runner and tool terminal.',
        'Complete provenance binding original terminal, source/model, stream and ACK/collection identities.',
        'Reviewed resource/byte bounds, serial scheduling, runtime/provider/initializer/protected-tree observations.',
        'Compiled Lean codec known-answer and roundtrip checks.',
        'All ten compiled-trust gates, original requirement D and final recursive-kernel/correspondence audits.',
    ],
    'actual_audit_accepted': False, 'original_D_satisfied': False,
    'execution_authorization': False, 'runtime_acceptance': False,
    'resource_acceptance': False, 'compiled_trust_acceptance': False,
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
    'schema': 'native_stderr_M2_independent_review_manifest_v1',
    'files': pins, 'file_count': len(pins), 'actual_Lean_or_collector_execution': False,
    'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False})
freeze_sha = save(FREEZE, {
    'schema': 'native_stderr_M2_independent_review_freeze_v1',
    'report': {'path': str(REPORT), 'sha256': report_sha},
    'manifest': {'path': str(MANIFEST), 'sha256': manifest_sha},
    'candidate_sources_unchanged': True, 'actual_Lean_or_collector_execution': False,
    'original_terminal_authenticated': False, 'original_D_satisfied': False,
    'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False})
assert not blocked
print(json.dumps({'report': report_sha, 'manifest': manifest_sha, 'freeze': freeze_sha,
                  'manifest_files': len(pins), 'total_finite_cases': 725}), flush=True)
