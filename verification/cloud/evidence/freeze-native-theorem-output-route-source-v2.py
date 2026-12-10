"""Freeze a repository-only output-route proposal; never execute Lean or IO APIs."""
from pathlib import Path
import copy
import datetime
import hashlib
import json

ROOT = Path('/workspace/conleche-to-hol-rocq')
C = ROOT / 'verification/cloud'
OUT = C / 'evidence/native-explicit-theorem-output-route-source-v2'
DOC = C / 'NATIVE_EXPLICIT_THEOREM_OUTPUT_ROUTE_SOURCE_V2.md'
RECORD = C / 'native-explicit-theorem-output-route-source-v2.json'
INPUTS = {}


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def identity(st):
    return [st.st_dev, st.st_ino, st.st_mode, st.st_nlink,
            st.st_size, st.st_mtime_ns, st.st_ctime_ns]


def read(path, expected=None):
    path = Path(path)
    if not path.is_absolute():
        path = ROOT / path
    assert path.is_relative_to(ROOT) and path.resolve(strict=True) == path
    before = identity(path.stat())
    raw = path.read_bytes()
    assert identity(path.stat()) == before
    actual = digest(raw)
    assert expected is None or actual == expected, str(path)
    row = {'bytes': len(raw), 'sha256': actual, 'identity': before}
    assert str(path) not in INPUTS or INPUTS[str(path)] == row
    INPUTS[str(path)] = row
    return raw


def load(path, expected=None):
    return json.loads(read(path, expected))


def save(path, value):
    raw = (json.dumps(value, indent=2, sort_keys=True, ensure_ascii=False,
                      allow_nan=False) + '\n').encode()
    with path.open('xb') as stream:
        stream.write(raw)
    return {'path': str(path.relative_to(ROOT)), 'bytes': len(raw), 'sha256': digest(raw)}


def manifest_member(directory, member, expected_manifest=None):
    path = C / 'evidence' / directory / 'manifest.json'
    manifest = load(path, expected_manifest)
    row = manifest['files'][member]
    target = ROOT / member if manifest.get('paths_relative_to') == 'repository_root' else path.parent / member
    raw = read(target, row['sha256'])
    assert len(raw) == row['bytes']
    return target, raw.decode('utf-8')


def span(source, first, last, claim):
    path, text = source
    lines = text.splitlines(keepends=True)
    starts = [i for i, line in enumerate(lines) if first in line]
    assert len(starts) == 1, (str(path), first, starts)
    start = starts[0]
    ends = [i for i in range(start, len(lines)) if last in lines[i]]
    assert ends, (str(path), last)
    end = ends[0]
    raw = ''.join(lines[start:end + 1]).encode()
    return {'path': str(path.relative_to(ROOT)), 'source_sha256': INPUTS[str(path)]['sha256'],
            'start_line': start + 1, 'end_line': end + 1, 'excerpt_sha256': digest(raw),
            'excerpt': raw.decode(), 'source_claim_only': claim}


def strict_literals(value):
    if value is None or type(value) is bool:
        return
    if type(value) is str:
        value.encode('utf-8', errors='strict')
        return
    if type(value) is list:
        for item in value: strict_literals(item)
        return
    if type(value) is dict:
        for key, item in value.items():
            assert type(key) is str
            strict_literals(key); strict_literals(item)
        return
    raise AssertionError('Numeric or non-JSON proposal value forbidden')


def check_interface(value):
    strict_literals(value)
    assert set(value) == {'schema', 'selected_route', 'invocation', 'raw_records',
                          'run_contract', 'collector_ack', 'collection_policy',
                          'preserved_requirements', 'actual_bindings', 'acceptance'}
    assert value['schema'] == 'native_explicit_theorem_output_route_interface_proposal_v2'
    assert value['selected_route'] == 'complete_raw_stderr_with_false_effective_stderrAsMessages'
    assert value['invocation'] == {
        'additional_cli_argument': '-DstderrAsMessages=false',
        'registered_option_name': 'stderrAsMessages',
        'option_accessor': 'Lean.Core.stderrAsMessages',
        'required_effective_option': False,
        'effective_option_checked_before_first_audit_write': True,
        'emitter_dispatch': 'existing run_cmd, no new custom command required',
        'emitter_writes': 'IO.getStderr -> FS.Stream.write canonical UTF-8 plus LF; flush after footer',
        'stream_replacement_allowed': False, 'option_mutation_allowed': False,
        'setup_incremental_run_or_plugin_flags_allowed': False,
        'weak_or_duplicate_option_allowed': False}
    assert value['raw_records'] == {
        'header_and_footer_schema': 'native_explicit_theorem_stderr_audit_raw_v1',
        'header_added_fields': {'auditChannel': 'stderr', 'stderrAsMessages': False},
        'all_other_M1_row_and_semantic_requirements_preserved': True}
    rc = value['run_contract']
    assert rc == {'schema': 'native_explicit_theorem_stderr_run_contract_v1',
                  'M1_fields_removed': ['expectedStderrSha256', 'expectedStderrBytes'],
                  'added_fields': {'auditChannel': 'stderr', 'requiredStderrAsMessages': False,
                                   'expectedStdoutSha256': digest(b''), 'expectedStdoutBytes': '0'},
                  'remaining_M1_fields_preserved': True,
                  'expected_audit_payload_hash_in_own_contract': None}
    ack = value['collector_ack']
    assert ack == {'schema': 'native_explicit_theorem_stderr_collector_ack_v1',
                   'fields': ['schema', 'nonce', 'runContractSha256', 'auditChannel',
                              'stdoutSha256', 'stdoutBytes', 'stderrSha256', 'stderrBytes',
                              'records', 'producerExit', 'collected', 'complete'],
                   'auditChannel': 'stderr', 'records_bound_to': 'complete raw stderr LF records',
                   'stdout_fields_describe': 'complete actual process stdout bytes',
                   'stderr_fields_describe': 'complete actual process stderr bytes',
                   'producerExit': '0', 'collected': True, 'complete': True,
                   'status': 'unimplemented required schema, not an actual ACK'}
    assert value['collection_policy'] == {
        'complete_both_streams_and_EOF_required': True,
        'stdout_required_empty': True, 'whole_stderr_is_audit_payload': True,
        'retain_original_raw_streams': True, 'explicit_terminal_collection_required': True,
        'flush_is_not_EOF_or_terminal_collection': True, 'extra_bytes_refused': True,
        'payload_extraction_filtering_stream_swapping_or_fallback_allowed': False,
        'M1_consumer_with_relabelled_ACK_allowed': False,
        'new_consumer_and_collector_review_required': True,
        'resource_bounds': None}
    assert value['preserved_requirements'] == {
        'M1_candidate_and_consumer_unchanged': True, 'eleven_imports_unchanged': True,
        'seven_environment_bindings_unchanged': True, 'all_ten_compiled_gates_open': True,
        'independent_provider_contract_and_collector_authentication_required': True,
        'exact_four_roots_and_kernel_graph_alias_checks_retained': True,
        'protected_tree_and_initializer_observation_required': True,
        'CLI_argument_alone_does_not_establish_effective_option': True,
        'current_Lean_stderr_to_external_OS_capture_correspondence_unproved': True}
    assert set(value['actual_bindings']) == {'effective_option', 'current_provider', 'OS_stream_correspondence',
        'CLI_command', 'nonce', 'run_contract', 'collector_ack', 'observed_stdout',
        'observed_stderr', 'completed_report'}
    assert all(v is None for v in value['actual_bindings'].values())
    assert value['acceptance'] == {'implementation_authorized': False, 'runtime_acceptance': False,
        'actual_Lean_execution': False, 'proof_acceptance': False, 'original_D_satisfied': False,
        'full_port_complete': False}


def main():
    OUT.mkdir(exist_ok=False)
    read(__file__)
    read(DOC)
    prior = {
        'native-explicit-theorem-transport-source-v1.json': 'b6fda6b9b05a33e2ce3b9a5cb887ccd27391fa93b6212a00faf6ea53953864ef',
        'native-explicit-theorem-transport-root-source-review-v1.json': '56c1e005912ebe8d93483306bd7152b461642197f27d3b49d7426595ad822ef9',
        'native-explicit-theorem-emitter-bindings-source-v1.json': '9ecde3f418e832ebcc3ae360e8f4ddbd9fab6547c17f6da8f7596e734c069964',
        'native-explicit-theorem-codec-source-v1.json': '2ccc08ad6d3707aef3174f50ac6c8747fbd0016bf0cb9553c624fedee97a13d5',
        'native-explicit-theorem-audit-root-source-review-v1.json': '1cfcb5d989db3ec64a6be3e32e88a06be05506b29d39837d8d5ee3f1b9d64032',
        'native-explicit-e7-source-acquisition-root-clearance-v1.json': '7a9c9b831a94d45141265c39e3e3599b8e10f93dd36c773d43875d6e32ff8118',
        'native-explicit-e7-source-acquisition-root-clearance-v3.json': '093efbf722c909924a6e027fd6e1f7f80703aa40db508684cb4ed2bdbfc38ce4',
        'native-explicit-e7-source-acquisition-root-clearance-v4.json': 'aaf1bf17ef28157ba2a7fb75d511f1609b89509014e38f9d36c5fa857fde34a1'}
    prior_docs = {name: load(C / name, sha) for name, sha in prior.items()}
    for filename in ['native-explicit-theorem-output-route-source-v1.json', 'evidence/native-explicit-theorem-output-route-source-v1/manifest.json', 'evidence/native-explicit-theorem-output-route-source-v1/source-freeze.json', 'evidence/native-explicit-theorem-output-route-source-v1/post-freeze-coercion-diagnosis.json']:
        load(C / filename)
    m1 = prior_docs['native-explicit-theorem-transport-source-v1.json']
    read(ROOT / m1['consumer']['path'], m1['consumer']['sha256'])
    read(ROOT / m1['alias_candidate']['path'], m1['alias_candidate']['sha256'])
    sources = {}
    theorem = 'native-explicit-theorem-audit-source-v1'
    for name in ['Lean/Elab/BuiltinEvalCommand.lean', 'Lean/Elab/Command.lean',
                 'Lean/Elab/Frontend.lean', 'Lean/Shell.lean']:
        sources[name] = manifest_member(theorem, 'verification/cloud/evidence/' + theorem + '/selected-nightly/' + name)
    for name in ['src/util/shell.cpp', 'src/shell/lean.cpp']:
        sources[name] = manifest_member(theorem, 'verification/cloud/evidence/' + theorem + '/selected-git/' + name)
    sources['Init/System/IO.lean'] = manifest_member('native-tool-observer-interface-v1', 'sources/conagua/Init/System/IO.lean')
    for version, names, manifest_sha, result_sha in [
        (1, ['Lean/Language/Lean.lean'], '8d121f852529f04ee16d619dfba2407b9409918dfbb1f3d491548acca5d600ef', '391831f31cbdda21a5767aaf1a0f238d6657d133aad7ddf585acd99ff3533a9f'),
        (3, ['Lean/CoreM.lean', 'Lean/Data/Options.lean', 'Lean/Message.lean'], 'ded81e41974b2c05016714d0444c64a678dff2d6afc695bb3f01f0a5395336eb', '0e240a80e70806d21197d3078ee962c02a239378379a41f0080c3e704aafe895'),
        (4, ['Lean/Language/Basic.lean'], '5406f2dc5253705c0df9c4bd40a3200937f83a786d6900783a6d5a3172ad2fb3', '8b5820faf8d280b488a97ece632ece04872a3bed23e66799409f4db717cd5904')]:
        directory = f'native-explicit-e7-source-capture-v{version}'
        result = load(C / 'evidence' / directory / 'result.json', result_sha)
        assert result['status'] == 'all_exact_source_leaves_copied_and_rehashed'
        assert result['all_source_bytes_and_identities_unchanged'] is True
        for name in names:
            sources[name] = manifest_member(directory, 'sources/nightly/' + name, manifest_sha)
    anchors = []
    def add(name, first, last, claim):
        anchors.append(span(sources[name], first, last, claim))
    add('Lean/Elab/BuiltinEvalCommand.lean', 'let (output, exOrRes) ← IO.FS.withIsolatedStreams', 'if !output.isEmpty then logInfoAt tk output', 'run_cmd evaluation captures stdout; stderr isolation depends on effective option')
    add('Lean/Elab/BuiltinEvalCommand.lean', '@[builtin_command_elab runCmd]', 'elabEvalCore false tk (← `(discard do $elems))', 'run_cmd uses the shown evaluation path')
    add('Lean/Language/Lean.lean', '  doElab (stx : Syntax)', '    let cmdState : Command.State := { cmdState with messages }', 'top-level commands independently use the conditional isolation wrapper')
    add('Init/System/IO.lean', 'def withIsolatedStreams [Monad m]', '  pure (out, r)', 'false isolateStderr selects id; stdin/stdout are still replaced')
    add('Init/System/IO.lean', 'structure FS.Stream where', '  deriving Inhabited', 'Stream.write accepts raw bytes; flush is an explicit IO operation')
    add('Init/System/IO.lean', '@[extern "lean_get_stdout"] opaque getStdout', '@[extern "lean_get_set_stderr"] opaque setStderr', 'getStderr is the current thread stream and a primitive; OS correspondence is not established')
    add('Lean/CoreM.lean', 'register_builtin_option stderrAsMessages : Bool', '}', 'stderrAsMessages defaults true')
    add('Lean/Data/Options.lean', 'protected def register [KVMap.Value α]', '$(quote name.getId) $decl)', 'registration uses the quoted bare option identifier, separate from accessor namespace')
    add('Lean/Shell.lean', 'def setConfigOption (opts : Options)', '      return opts.set name val', 'CLI parsing defers unknown option validation until imports')
    add('Lean/Shell.lean', "  | 'D' => -- `-D name=value`", '    return {opts with forwardedArgs, leanOpts}', 'D updates leanOpts')
    add('Lean/Shell.lean', '/-- Returns any option overrides Lean was built with', 'opaque Internal.getOptionOverrides (_ : Unit) : Options', 'build-time override getter is an opaque primitive')
    add('Lean/Shell.lean', 'def shellMain (args : List String)', '  if opts.printPrefix then', 'build-time option overrides are merged after CLI parsing')
    add('Lean/Shell.lean', '  let env? ← Elab.runFrontend contents opts.leanOpts', '    (incrHeaderSaveFileName? := opts.incrHeaderSaveFileName?)', 'shell supplies options and JSON-output choice to frontend')
    add('Lean/Elab/Frontend.lean', '  -- default to async elaboration;', '  let old? ← incrLoadFileName?.mapM', 'frontend defaults async only if unset; setup options can override CLI and are excluded')
    add('Lean/Language/Lean.lean', 'def setOption (opts : Options)', 'def reparseOptions (opts : Options)', 'registered Boolean accepts true/false and no alternative spelling')
    add('Lean/Language/Lean.lean', 'def reparseOptions (opts : Options)', "  return opts'", 'post-import validation rejects unknown strong option names')
    add('Lean/Language/Lean.lean', '      -- now that imports have been loaded, check options again', '      let cmdState := Elab.Command.mkState headerEnv msgLog opts', 'validated options initialize command state')
    add('Lean/Elab/Command.lean', 'def wrapAsyncAsSnapshot {α : Type}', '      let tid ← IO.getTID', 'additional command async wrapper uses the same option; async trust remains separate')
    add('Lean/CoreM.lean', 'def wrapAsyncAsSnapshot {α : Type}', '      let tid ← IO.getTID', 'additional Core async wrapper uses the same option')
    add('src/util/shell.cpp', '    lean_enable_initializer_execution();', '    lean::io_mark_end_initialization();', 'C++ enables initializers before CLI option processing')
    add('Lean/Shell.lean', "  | 'J' => -- `--json`", '    return {opts with jsonOutput := true}', 'JSON diagnostic alternative selects jsonOutput')
    add('Lean/Language/Basic.lean', 'private def reportMessages (msgLog : MessageLog)', '    return numErrors', 'JSON reports nonsilent diagnostics through toJson/compress; error limits and overrides apply')
    add('Lean/Language/Basic.lean', 'def SnapshotTree.runAndReport (s : SnapshotTree)', '  return numErrors > 0', 'snapshot reporting is an additional traversal stage')
    add('Lean/Message.lean', 'protected def toString (msgData : MessageData)', 'instance : Coe String MessageData', 'captured String becomes Format-backed MessageData and is formatted again')
    add('Lean/Message.lean', '@[inline] def serialize (msg : Message)', '  return inline <| toJson (← msg.serialize)', 'diagnostic JSON contains serialized formatted message data')
    interface = {
        'schema': 'native_explicit_theorem_output_route_interface_proposal_v2',
        'selected_route': 'complete_raw_stderr_with_false_effective_stderrAsMessages',
        'invocation': {'additional_cli_argument': '-DstderrAsMessages=false',
            'registered_option_name': 'stderrAsMessages', 'option_accessor': 'Lean.Core.stderrAsMessages',
            'required_effective_option': False, 'effective_option_checked_before_first_audit_write': True,
            'emitter_dispatch': 'existing run_cmd, no new custom command required',
            'emitter_writes': 'IO.getStderr -> FS.Stream.write canonical UTF-8 plus LF; flush after footer',
            'stream_replacement_allowed': False, 'option_mutation_allowed': False,
            'setup_incremental_run_or_plugin_flags_allowed': False, 'weak_or_duplicate_option_allowed': False},
        'raw_records': {'header_and_footer_schema': 'native_explicit_theorem_stderr_audit_raw_v1',
            'header_added_fields': {'auditChannel': 'stderr', 'stderrAsMessages': False},
            'all_other_M1_row_and_semantic_requirements_preserved': True},
        'run_contract': {'schema': 'native_explicit_theorem_stderr_run_contract_v1',
            'M1_fields_removed': ['expectedStderrSha256', 'expectedStderrBytes'],
            'added_fields': {'auditChannel': 'stderr', 'requiredStderrAsMessages': False,
                'expectedStdoutSha256': digest(b''), 'expectedStdoutBytes': '0'},
            'remaining_M1_fields_preserved': True, 'expected_audit_payload_hash_in_own_contract': None},
        'collector_ack': {'schema': 'native_explicit_theorem_stderr_collector_ack_v1',
            'fields': ['schema', 'nonce', 'runContractSha256', 'auditChannel', 'stdoutSha256', 'stdoutBytes',
                'stderrSha256', 'stderrBytes', 'records', 'producerExit', 'collected', 'complete'],
            'auditChannel': 'stderr', 'records_bound_to': 'complete raw stderr LF records',
            'stdout_fields_describe': 'complete actual process stdout bytes',
            'stderr_fields_describe': 'complete actual process stderr bytes',
            'producerExit': '0', 'collected': True, 'complete': True,
            'status': 'unimplemented required schema, not an actual ACK'},
        'collection_policy': {'complete_both_streams_and_EOF_required': True,
            'stdout_required_empty': True, 'whole_stderr_is_audit_payload': True,
            'retain_original_raw_streams': True, 'explicit_terminal_collection_required': True,
            'flush_is_not_EOF_or_terminal_collection': True, 'extra_bytes_refused': True,
            'payload_extraction_filtering_stream_swapping_or_fallback_allowed': False,
            'M1_consumer_with_relabelled_ACK_allowed': False,
            'new_consumer_and_collector_review_required': True, 'resource_bounds': None},
        'preserved_requirements': {'M1_candidate_and_consumer_unchanged': True,
            'eleven_imports_unchanged': True, 'seven_environment_bindings_unchanged': True,
            'all_ten_compiled_gates_open': True,
            'independent_provider_contract_and_collector_authentication_required': True,
            'exact_four_roots_and_kernel_graph_alias_checks_retained': True,
            'protected_tree_and_initializer_observation_required': True,
            'CLI_argument_alone_does_not_establish_effective_option': True,
            'current_Lean_stderr_to_external_OS_capture_correspondence_unproved': True},
        'actual_bindings': {name: None for name in ['effective_option', 'current_provider',
            'OS_stream_correspondence', 'CLI_command', 'nonce', 'run_contract', 'collector_ack',
            'observed_stdout', 'observed_stderr', 'completed_report']},
        'acceptance': {'implementation_authorized': False, 'runtime_acceptance': False,
            'actual_Lean_execution': False, 'proof_acceptance': False, 'original_D_satisfied': False,
            'full_port_complete': False}}
    check_interface(interface)
    results = [{'name': 'exact_closed_interface_proposal', 'expected': 'accept', 'passed': True}]
    mutations = [
        (['raw_records', 'header_added_fields', 'stderrAsMessages'], 0),
        (['invocation', 'required_effective_option'], 0.0),
        (['collector_ack', 'complete'], 1),
        (['preserved_requirements', 'all_ten_compiled_gates_open'], 1.0),
        (['acceptance', 'full_port_complete'], 0),
        (['selected_route'], 'stdout'),
        (['invocation', 'additional_cli_argument'], '-DCore.stderrAsMessages=false'),
        (['invocation', 'required_effective_option'], True),
        (['invocation', 'effective_option_checked_before_first_audit_write'], False),
        (['invocation', 'stream_replacement_allowed'], True),
        (['invocation', 'option_mutation_allowed'], True),
        (['invocation', 'setup_incremental_run_or_plugin_flags_allowed'], True),
        (['invocation', 'weak_or_duplicate_option_allowed'], True),
        (['raw_records', 'header_added_fields', 'auditChannel'], 'stdout'),
        (['raw_records', 'header_added_fields', 'stderrAsMessages'], True),
        (['run_contract', 'added_fields', 'expectedStdoutBytes'], '1'),
        (['run_contract', 'added_fields', 'expectedStdoutSha256'], '0' * 64),
        (['run_contract', 'expected_audit_payload_hash_in_own_contract'], '0' * 64),
        (['collector_ack', 'schema'], 'native_explicit_theorem_collector_ack_v1'),
        (['collector_ack', 'records_bound_to'], 'stdout lines'),
        (['collector_ack', 'stdout_fields_describe'], 'audit stderr relabelled as stdout'),
        (['collector_ack', 'producerExit'], '1'),
        (['collector_ack', 'complete'], False),
        (['collection_policy', 'complete_both_streams_and_EOF_required'], False),
        (['collection_policy', 'stdout_required_empty'], False),
        (['collection_policy', 'flush_is_not_EOF_or_terminal_collection'], False),
        (['collection_policy', 'payload_extraction_filtering_stream_swapping_or_fallback_allowed'], True),
        (['collection_policy', 'M1_consumer_with_relabelled_ACK_allowed'], True),
        (['preserved_requirements', 'all_ten_compiled_gates_open'], False),
        (['preserved_requirements', 'current_Lean_stderr_to_external_OS_capture_correspondence_unproved'], False),
        (['actual_bindings', 'effective_option'], False),
        (['actual_bindings', 'observed_stderr'], ''),
        (['acceptance', 'full_port_complete'], True)]
    for route, value in mutations:
        changed = copy.deepcopy(interface)
        node = changed
        for name in route[:-1]:
            node = node[name]
        node[route[-1]] = value
        try:
            check_interface(changed)
        except AssertionError:
            results.append({'name': '.'.join(route), 'expected': 'refuse', 'passed': True})
        else:
            raise AssertionError('mutation accepted: ' + '.'.join(route))
    # A tiny source-transcription illustration, not execution of a Lean stream.
    models = []
    for top in [False, True]:
        for nested in [False, True]:
            for channel in ['stdout', 'stderr']:
                reaches_outer = channel == 'stderr' and not top and not nested
                models.append({'top_isolateStderr': top, 'nested_isolateStderr': nested,
                    'channel': channel, 'source_model_reaches_inherited_stream': reaches_outer})
    assert sum(row['source_model_reaches_inherited_stream'] for row in models) == 1
    refs = {}
    refs['interface'] = save(OUT / 'successor-interface.json', interface)
    refs['anchors'] = save(OUT / 'source-anchors.json', {'schema': 'native_output_route_source_anchors_v2',
        'anchors': anchors, 'scope': 'selected retained source text only; no actual runtime observation'})
    refs['validation'] = save(OUT / 'finite-source-validation.json', {
        'schema': 'native_output_route_finite_source_validation_v2', 'cases': results,
        'positive': 1, 'negative': len(mutations), 'all_pass': True,
        'nested_isolation_source_model_cases': models,
        'actual_Lean_or_collector_execution': False, 'runtime_acceptance': False,
        'proof_acceptance': False, 'full_port_complete': False})
    # Finish by rehashing exactly the bound repository source and controls.
    for path, row in list(INPUTS.items()):
        read(path, row['sha256'])
    refs['inputs'] = save(OUT / 'input-pins.json', {'schema': 'native_output_route_input_pins_v2',
        'files': INPUTS, 'repository_only': True, 'failed_E7_V2_used': False})
    record = {'schema': 'native_explicit_theorem_output_route_source_v2',
        'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'status': 'source_route_proposal_pending_independent_and_root_review',
        'selected_route': interface['selected_route'], 'document': {
            'path': str(DOC.relative_to(ROOT)), 'sha256': INPUTS[str(DOC)]['sha256']},
        'evidence': refs, 'checked_inputs': len(INPUTS), 'source_anchor_count': len(anchors),
        'source_owner_count': len(sources), 'pure_contract_cases': len(results),
        'source_isolation_model_cases': len(models),
        'old_M1_stdout_consumer_unchanged': True, 'successor_consumer_implemented': False,
        'successor_collector_implemented': False, 'emitter_implemented': False,
        'old_binding_codec_alias_and_import_freezes_unchanged': True,
        'JSON_diagnostic_route_not_selected_not_proved_lossy': True,
        'effective_option_and_current_OS_stderr_binding_observed': False,
        'all_actual_bindings': interface['actual_bindings'],
        'original_D_satisfied': False, 'actual_Lean_execution': False,
        'source_acquisition': False, 'actual_provider_or_process_or_archive_or_lock_access': False,
        'implementation_authorized': False, 'execution_authorization': False,
        'runtime_acceptance': False, 'proof_acceptance': False, 'full_port_complete': False}
    record_ref = save(RECORD, record)
    paths = [Path(__file__), DOC, RECORD, *[ROOT / row['path'] for row in refs.values()]]
    files = {}
    for path in paths:
        raw = path.read_bytes()
        files[str(path.relative_to(ROOT))] = {'bytes': len(raw), 'sha256': digest(raw)}
    manifest_ref = save(OUT / 'manifest.json', {'schema': 'native_output_route_source_manifest_v2',
        'paths_relative_to': 'repository_root', 'files': files, 'source_only': True,
        'proof_acceptance': False, 'runtime_acceptance': False, 'full_port_complete': False})
    freeze_ref = save(OUT / 'source-freeze.json', {'schema': 'native_output_route_source_freeze_v2',
        'candidate': record_ref, 'manifest': manifest_ref, 'source_only': True,
        'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False})
    print(json.dumps({'candidate': record_ref['sha256'], 'manifest': manifest_ref['sha256'],
                      'freeze': freeze_ref['sha256'], 'inputs': len(INPUTS),
                      'anchors': len(anchors), 'pure_cases': len(results),
                      'source_model_cases': len(models), 'full_port_complete': False}))


if __name__ == '__main__':
    main()
