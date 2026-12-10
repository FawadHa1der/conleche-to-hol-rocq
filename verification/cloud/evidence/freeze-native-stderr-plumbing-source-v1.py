"""Freeze only retained source files and pure outputs for uninvoked stderr plumbing."""
from pathlib import Path
import datetime
import hashlib
import json
import re

ROOT = Path('/workspace/conleche-to-hol-rocq')
C = ROOT / 'verification/cloud'
OUT = C / 'evidence/native-explicit-theorem-stderr-plumbing-source-v1'
PINS = {}

def bind(path, expected=None):
    path = Path(path)
    if not path.is_absolute(): path = ROOT / path
    assert path.is_relative_to(ROOT) and path.resolve(strict=True) == path
    assert not str(path).endswith(('.tar', '.tgz', '.tar.gz', '.tar.xz', '.tar.zst', '.zip', '.7z'))
    a = path.stat(); before = [a.st_dev, a.st_ino, a.st_size, a.st_mtime_ns, a.st_ctime_ns]
    raw = path.read_bytes(); digest = hashlib.sha256(raw).hexdigest()
    b = path.stat(); assert before == [b.st_dev, b.st_ino, b.st_size, b.st_mtime_ns, b.st_ctime_ns]
    assert expected is None or digest == expected, str(path)
    row = dict(bytes=len(raw), sha256=digest, identity=before)
    assert str(path) not in PINS or PINS[str(path)] == row
    PINS[str(path)] = row
    return dict(path=str(path.relative_to(ROOT)), bytes=len(raw), sha256=digest)

def load(path, expected=None):
    ref = bind(path, expected)
    return json.loads((ROOT / ref['path']).read_bytes())

def save(path, value):
    raw = (json.dumps(value, indent=2, sort_keys=True, ensure_ascii=False, allow_nan=False) + '\n').encode()
    with path.open('xb') as f: f.write(raw)
    return dict(path=str(path.relative_to(ROOT)), bytes=len(raw), sha256=hashlib.sha256(raw).hexdigest())

def main():
    route_path = C / 'native-explicit-theorem-output-route-root-source-review-v1.json'
    route = load(route_path, '70dcf0e7c00bca92a7b368eb08f52d709766570cdaf1441216dfb68f1feac256')
    assert route['source_review_passed'] and route['source_implementation_authorized'] and not route['actual_execution_authorized']
    codec_root_path = C / 'native-explicit-theorem-bindings-codec-root-source-review-v1.json'
    codec_root = load(codec_root_path, 'c567254679621eee45e3a0e17bbf26fdf3488c94700439676737d0f53c8ab86e')
    assert codec_root['source_review_passed'] and not codec_root['execution_authorization']
    m2_path = C / 'native-explicit-theorem-transport-m2-source-v1.json'
    m2 = load(m2_path, 'e0a928076359efc3d34b896301bd3467e99f6042d0790c69a8460859f5facd1e')
    m2_dir = C / 'evidence/native-explicit-theorem-transport-m2-source-v1'
    m2_manifest = load(m2_dir / 'manifest.json', 'eaed55887bcd3954e3241e3f5687eea44a972f1f3f8d3ee463dddce38bd75c8b')
    for path, ref in m2_manifest['files'].items(): bind(path, ref['sha256'])
    bind(m2_dir / 'source-freeze.json', '0d6a9ebb4c713f3dcadfac9da2193781ebba012ee282760aa181b03729aeec11')
    bind(C / 'evidence/native-explicit-theorem-transport-m2-freeze-terminal-v1.json',
        'd7bb4a79789b9cc0487f76382abc4f9d1d1eb1a94cc4ebb16183bfab17807641')
    old = C / 'evidence/native-explicit-theorem-audit-source-v1'
    modules = [old / 'NativeExplicitAuditV1.lean',
        C / 'evidence/native-explicit-theorem-emitter-bindings-source-v1/EmitterBindings.lean',
        C / 'evidence/native-explicit-theorem-codec-source-v1/CanonicalHash.lean',
        C / 'evidence/native-explicit-theorem-codec-source-v1/StructuralJson.lean']
    for path in modules:
        bind(path, codec_root['checked_files'][str(path)])
    bind(old / 'source_spec_model.py', codec_root['checked_files'][str(old / 'source_spec_model.py')])
    old_hashes = {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in modules}
    source = (OUT / 'RawStderrPlumbing.lean').read_bytes()
    assembled = (OUT / 'NativeExplicitAuditStderrPlumbingV1.lean').read_bytes()
    assert assembled == b'\n'.join([p.read_bytes() for p in modules] + [source])
    assert re.findall(rb'^import .+$', assembled, re.M) == re.findall(rb'^import .+$', modules[0].read_bytes(), re.M)
    assert len(re.findall(rb'^import .+$', assembled, re.M)) == 11
    assert len(re.findall(rb'"CONLECHE_AUDIT_[A-Z0-9_]+"', assembled)) == 7
    anchors_path = C / 'evidence/native-explicit-theorem-output-route-source-v2/source-anchors.json'
    retained = load(anchors_path, route['checked_files'][str(anchors_path)])
    anchors = []
    for item in retained['anchors']:
        bind(item['path'], item['source_sha256'])
        raw = (ROOT / item['path']).read_bytes()
        excerpt = b''.join(raw.splitlines(keepends=True)[item['start_line']-1:item['end_line']])
        assert excerpt.decode() == item['excerpt'] and hashlib.sha256(excerpt).hexdigest() == item['excerpt_sha256']
        anchors.append(item)
    command = old / 'selected-nightly/Lean/Elab/Command.lean'
    command_ref = bind(command, route['checked_files'][str(command)])
    lines = command.read_bytes().splitlines(keepends=True)
    for first, last, claim in [(230, 232, 'CommandElabM getOptions reads current scope options'),
        (322, 327, 'CommandElabM IO lift converts errors to elaborator exceptions')]:
        excerpt = b''.join(lines[first-1:last])
        anchors.append(dict(path=command_ref['path'], source_sha256=command_ref['sha256'],
            start_line=first, end_line=last, excerpt=excerpt.decode(), excerpt_sha256=hashlib.sha256(excerpt).hexdigest(),
            source_claim_only=claim))
    for path in [Path(__file__), C / 'NATIVE_EXPLICIT_THEOREM_STDERR_PLUMBING_SOURCE_V1.md', *sorted(OUT.iterdir())]:
        assert path.is_file(); bind(path)
    tests = load(OUT / 'pure-source-results-v1.json')
    assert tests['total'] == tests['passed'] == 187 and tests['failed'] == []
    assert not tests['actual_Lean_execution'] and not tests['semantic_supplier_implemented']
    terminal = load(OUT / 'exact-pure-tool-collection.json')
    assert terminal['invocation']['tool_result']['exit_code'] == 0
    assert json.loads(terminal['invocation']['tool_result']['output']) == dict(total=187, passed=187, failed=[])
    anchors_ref = save(OUT / 'source-anchors.json', dict(schema='native_stderr_plumbing_source_anchors_v1',
        anchors=anchors, source_only=True, actual_stream_or_option_observation=False))
    scope = dict(schema='native_stderr_plumbing_scope_v1',
        implemented=['pure M2 header and footer framing', 'existing canonical UTF8 plus LF line encoding',
            'effective inner option guard before seven-binding read and stream writes',
            'uninvoked direct current-stderr byte sink with flush after footer'],
        absent=['actual semantic supplier and invocation', 'checked environment and ConstantInfo enumeration',
            'actual kernel root/type/proof judgments', 'raw/alpha/alias comparisons',
            'independent recursor-aware dependency/axiom graphs', 'actual compiled-view enumeration',
            'semantic completion-field production', 'authenticated noncircular run-contract supplier',
            'authenticated provider table, original process collector and complete terminal binding'],
        supplied_input_is_not_observation=True, supplied_footer_is_not_semantic_completion=True,
        inner_option_does_not_authenticate_outer_wrapper=True, flush_is_not_EOF_or_collected_exit=True,
        unchanged_parts=old_hashes, imports=11, environment_names=7,
        m2_review_status_at_construction=m2['status'],
        compiled_gates_open=['environment_enumeration_provider', 'private_ir_companions',
            'initializer_source_ir_native_order', 'source_compiler_evaluation',
            'compiled_provider_resolution', 'replacement_correspondence',
            'csimp_history_phase_callsites', 'ptr_eq_representation',
            'kernel_ffi_authentication', 'protected_tree_no_artifacts'],
        actual_cli=None, actual_environment=None, actual_stream=None, actual_stdout=None,
        actual_stderr=None, actual_provider=None, actual_kernel=None, actual_terminal=None,
        actual_Lean_execution=False, emitter_complete=False, execution_authorization=False,
        proof_acceptance=False, full_port_complete=False)
    scope_ref = save(OUT / 'implementation-scope.json', scope)
    for path, row in list(PINS.items()): bind(path, row['sha256'])
    pins_ref = save(OUT / 'input-pins.json', dict(schema='native_stderr_plumbing_input_pins_v1',
        files=PINS, repository_source_only=True, review_roots_bound_without_revalidating_all_transitive_history=True,
        archives_and_actual_providers_not_read=True))
    record = dict(schema='native_explicit_theorem_stderr_plumbing_source_v1',
        status='uninvoked_plumbing_source_pending_independent_and_root_review',
        recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
        root_route_review=bind(route_path), bindings_codec_root_review=bind(codec_root_path),
        m2_candidate=bind(m2_path), source=bind(OUT / 'RawStderrPlumbing.lean'),
        assembled_source=bind(OUT / 'NativeExplicitAuditStderrPlumbingV1.lean'),
        document=bind(C / 'NATIVE_EXPLICIT_THEOREM_STDERR_PLUMBING_SOURCE_V1.md'),
        tests=bind(OUT / 'pure-source-results-v1.json'), exact_pure_tool_collection=bind(OUT / 'exact-pure-tool-collection.json'),
        source_anchors=anchors_ref, implementation_scope=scope_ref, input_pins=pins_ref,
        checked_inputs=len(PINS), exact_source_spans=len(anchors), pure_source_cases=187,
        frozen_modules_preserved_byte_for_byte=True, exact_eleven_imports=True, exact_seven_bindings=True,
        distinct_M2_raw_schema=True, M2_contract_ACK_collection_schemas_unchanged=True,
        no_semantic_provider_stubs=True, no_sourceAuditComplete_producer=True,
        pure_supplier_absent=True, complete_emitter_implemented=False,
        noncircular_run_contract_supplier_absent=True, supplied_data_not_authenticated=True,
        effective_inner_false_not_outer_wrapper_authentication=True,
        actual_thread_stderr_to_OS_capture_correspondence_open=True,
        preencode_memory_budget_unmeasured=True, all_ten_compiled_gates_open=True,
        actual_Lean_or_collector_execution=False, actual_audit_accepted=False,
        original_D_satisfied=False, execution_authorization=False,
        proof_acceptance=False, compiled_trust_acceptance=False,
        resource_acceptance=False, runtime_acceptance=False, full_port_complete=False)
    candidate = save(C / 'native-explicit-theorem-stderr-plumbing-source-v1.json', record)
    paths = [Path(__file__), ROOT / candidate['path'], ROOT / record['document']['path'], *sorted(OUT.iterdir())]
    files = {}
    for path in paths:
        ref = bind(path); files[ref['path']] = dict(bytes=ref['bytes'], sha256=ref['sha256'])
    manifest = save(OUT / 'manifest.json', dict(schema='native_stderr_plumbing_manifest_v1',
        files=files, paths_relative_to='repository_root', source_only=True, proof_acceptance=False, full_port_complete=False))
    freeze = save(OUT / 'source-freeze.json', dict(schema='native_stderr_plumbing_freeze_v1',
        candidate=candidate, manifest=manifest, source_only=True, execution_authorization=False,
        proof_acceptance=False, full_port_complete=False))
    print(json.dumps(dict(candidate=candidate['sha256'], manifest=manifest['sha256'], freeze=freeze['sha256'],
        checked_inputs=record['checked_inputs'], source_spans=len(anchors), pure_cases=187, full_port_complete=False)))

if __name__ == '__main__': main()
