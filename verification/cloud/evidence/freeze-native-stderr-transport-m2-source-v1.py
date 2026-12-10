"""Freeze repository-only M2 source and pure results; hashes never decode arbitrary fixtures."""
from pathlib import Path
import ast
import datetime
import hashlib
import json

ROOT = Path('/workspace/conleche-to-hol-rocq')
C = ROOT / 'verification/cloud'
OUT = C / 'evidence/native-explicit-theorem-transport-m2-source-v1'
INPUTS = {}


def identity(st):
    return [st.st_dev, st.st_ino, st.st_mode, st.st_nlink, st.st_size, st.st_mtime_ns, st.st_ctime_ns]


def bind(path, expected=None):
    path = Path(path)
    if not path.is_absolute(): path = ROOT / path
    assert path.is_relative_to(ROOT) and path.resolve(strict=True) == path
    assert not str(path).endswith(('.tar', '.tgz', '.tar.gz', '.tar.xz', '.tar.zst', '.zip', '.7z'))
    before = identity(path.stat()); h = hashlib.sha256(); count = 0
    with path.open('rb') as stream:
        while chunk := stream.read(1048576): h.update(chunk); count += len(chunk)
    assert identity(path.stat()) == before
    digest = h.hexdigest(); assert expected is None or digest == expected, str(path)
    row = {'bytes': count, 'sha256': digest, 'identity': before}
    assert str(path) not in INPUTS or INPUTS[str(path)] == row
    INPUTS[str(path)] = row
    return {'path': str(path.relative_to(ROOT)), 'bytes': count, 'sha256': digest}


def load(path, expected=None):
    ref = bind(path, expected)
    return json.loads((ROOT / ref['path']).read_bytes())


def save(path, value):
    raw = (json.dumps(value, indent=2, sort_keys=True, ensure_ascii=False, allow_nan=False) + '\n').encode()
    with path.open('xb') as stream: stream.write(raw)
    return {'path': str(path.relative_to(ROOT)), 'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}


def main():
    root = load(C / 'native-explicit-theorem-transport-root-source-review-v1.json',
        '56c1e005912ebe8d93483306bd7152b461642197f27d3b49d7426595ad822ef9')
    for path, sha in root['checked_files'].items(): bind(path, sha)
    route = load(C / 'native-explicit-theorem-output-route-root-source-review-v1.json',
        '70dcf0e7c00bca92a7b368eb08f52d709766570cdaf1441216dfb68f1feac256')
    assert route['source_review_passed'] is True and route['source_implementation_authorized'] is True
    assert route['actual_execution_authorized'] is False
    for path, sha in route['checked_files'].items(): bind(path, sha)
    bindings = load(C / 'native-explicit-theorem-emitter-bindings-source-v1.json',
        '9ecde3f418e832ebcc3ae360e8f4ddbd9fab6547c17f6da8f7596e734c069964')
    codec = load(C / 'native-explicit-theorem-codec-source-v1.json',
        '2ccc08ad6d3707aef3174f50ac6c8747fbd0016bf0cb9553c624fedee97a13d5')
    for path in [Path(__file__), C / 'evidence/prepare-native-stderr-transport-m2-v1.py',
                 C / 'evidence/prepare-native-stderr-transport-m2-tests-v1.py',
                 C / 'NATIVE_EXPLICIT_THEOREM_TRANSPORT_M2_SOURCE_V1.md']:
        bind(path)
    for path in sorted(OUT.iterdir()):
        assert path.is_file(); bind(path)
    tests = load(OUT / 'test-results-v1.json')
    assert tests['total'] == tests['passed'] == 541 and tests['failed'] == []
    assert tests['actual_Lean_execution'] is False and tests['actual_audit_accepted'] is False
    collection = load(OUT / 'exact-pure-tool-collection.json')
    assert collection['start']['tool_result']['session_id'] == 56624
    assert collection['terminal']['tool_result']['exit_code'] == 0
    assert json.loads(collection['terminal']['tool_result']['output']) == {'total': 541, 'passed': 541, 'failed': []}
    consumer = (OUT / 'stderr_consumer.py').read_text()
    old = (C / 'evidence/native-explicit-theorem-transport-source-v1/transport_consumer.py').read_text()
    before, after = ast.parse(old), ast.parse(consumer)
    defs0 = {n.name: n for n in before.body if isinstance(n, ast.FunctionDef)}
    defs1 = {n.name: n for n in after.body if isinstance(n, ast.FunctionDef)}
    stable = set(defs0) - {'contract_check', 'validate_stream'}
    assert len(stable) == 20
    assert all(ast.dump(defs0[n], include_attributes=False) == ast.dump(defs1[n], include_attributes=False) for n in stable)
    imports = [n for n in after.body if isinstance(n, (ast.Import, ast.ImportFrom))]
    assert [ast.dump(n, include_attributes=False) for n in imports] == [ast.dump(n, include_attributes=False) for n in before.body if isinstance(n, (ast.Import, ast.ImportFrom))]
    assert [name.name for n in imports for name in n.names] == ['hashlib', 'json', 're']
    forbidden_calls = {'open', 'exec', 'eval', '__import__', 'Popen', 'run', 'socket', 'read_bytes', 'write_bytes', 'read_text', 'write_text'}
    for node in ast.walk(after):
        if isinstance(node, ast.Call):
            name = node.func.id if isinstance(node.func, ast.Name) else node.func.attr if isinstance(node.func, ast.Attribute) else None
            assert name not in forbidden_calls, name
    semantic0 = old.split('    constants, by_name, const_rows =', 1)[1].split("    return {'schema':", 1)[0]
    semantic1 = consumer.split('    constants, by_name, const_rows =', 1)[1].split("    return {'schema':", 1)[0]
    assert semantic0 == semantic1
    globals0 = {n.targets[0].id: n.value for n in before.body if isinstance(n, ast.Assign) and isinstance(n.targets[0], ast.Name)}
    globals1 = {n.targets[0].id: n.value for n in after.body if isinstance(n, ast.Assign) and isinstance(n.targets[0], ast.Name)}
    assert ast.dump(globals0['GATES']) == ast.dump(globals1['GATES'])
    for path, row in list(INPUTS.items()): bind(path, row['sha256'])
    input_ref = save(OUT / 'input-pins.json', {'schema': 'native_stderr_M2_source_input_pins_v1',
        'files': INPUTS, 'repository_only': True, 'external_path_labels_not_dereferenced': True,
        'compressed_inventory_metadata_hashed_only': True, 'actual_Lean_or_collector_execution': False})
    positive = sum(row['detail'] == 'accepted synthetic consistency' for row in tests['cases'])
    doc = bind(C / 'NATIVE_EXPLICIT_THEOREM_TRANSPORT_M2_SOURCE_V1.md')
    record = {
        'schema': 'native_explicit_theorem_transport_M2_source_v1',
        'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'status': 'source_implementation_pending_independent_and_root_review',
        'milestone': 'M2_pure_stderr_consumer_and_collector_source_contract',
        'document': doc, 'consumer': bind(OUT / 'stderr_consumer.py'),
        'collector_contract': bind(OUT / 'collector-source-contract.json'),
        'source_conservation': bind(OUT / 'source-conservation.json'),
        'source_diff': bind(OUT / 'm1-m2-source.diff'), 'tests': bind(OUT / 'test-results-v1.json'),
        'exact_pure_tool_collection': bind(OUT / 'exact-pure-tool-collection.json'),
        'input_pins': input_ref, 'checked_inputs': len(INPUTS),
        'unchanged_M1_AST_functions': 20,
        'full_constant_root_graph_compiled_view_obligations_footer_block_byte_identical': True,
        'provider_environment_authority_contract_tail_byte_identical': True,
        'old_M1_files_unchanged': True, 'alias_eleven_imports_and_seven_bindings_unchanged': True,
        'distinct_stderr_raw_run_contract_ACK_and_collection_schemas': True,
        'complete_actual_named_channel_byte_arguments_required': True,
        'no_synthetic_stream_swap_or_M1_consumer_call': True,
        'ACK_and_collection_exact_canonical_bytes_bound': True,
        'reported_both_EOF_complete_nontruncated_and_collected_zero_terminal_required': True,
        'collection_record_is_not_original_runner_or_tool_terminal': True,
        'original_terminal_provenance_and_supplier_authentication_open': True,
        'inner_false_option_not_authentication_of_outer_condition': True,
        'current_stderr_to_OS_capture_correspondence_open': True,
        'all_ten_compiled_gates_remain_open': True,
        'positive_synthetic_cases': positive, 'negative_synthetic_cases': 541 - positive,
        'total_passing_cases': 541, 'adapted_M1_prefix_cases': 429, 'additional_M2_cases': 112,
        'actual_process_collector_implemented': False, 'emitter_implemented': False,
        'actual_Lean_or_collector_execution': False, 'actual_runtime_or_artifacts_observed': False,
        'actual_audit_accepted': False, 'original_D_satisfied': False,
        'execution_authorization': False, 'proof_acceptance': False,
        'compiled_trust_acceptance': False, 'resource_acceptance': False,
        'runtime_acceptance': False, 'full_port_complete': False}
    candidate = save(C / 'native-explicit-theorem-transport-m2-source-v1.json', record)
    files = {}
    paths = [ROOT / candidate['path'], Path(__file__), C / 'evidence/prepare-native-stderr-transport-m2-v1.py',
        C / 'evidence/prepare-native-stderr-transport-m2-tests-v1.py', ROOT / doc['path'], *sorted(OUT.iterdir())]
    for path in paths:
        ref = bind(path); files[ref['path']] = {'bytes': ref['bytes'], 'sha256': ref['sha256']}
    manifest = save(OUT / 'manifest.json', {'schema': 'native_stderr_M2_source_manifest_v1',
        'paths_relative_to': 'repository_root', 'files': files, 'source_only': True,
        'actual_Lean_or_collector_execution': False, 'proof_acceptance': False, 'full_port_complete': False})
    freeze = save(OUT / 'source-freeze.json', {'schema': 'native_stderr_M2_source_freeze_v1',
        'candidate': candidate, 'manifest': manifest, 'source_only': True,
        'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False})
    print(json.dumps({'candidate': candidate['sha256'], 'manifest': manifest['sha256'],
        'freeze': freeze['sha256'], 'checked_inputs': record['checked_inputs'],
        'pure_cases': 541, 'positive': positive, 'negative': 541 - positive, 'full_port_complete': False}))


if __name__ == '__main__': main()
