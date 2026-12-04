"""Freeze an independent retained-source review; no native/provider operations."""
import hashlib
import json
from pathlib import Path

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
E = C / 'evidence'
O = E / 'native-explicit-theorem-audit-independent-source-review-v1'

def sha(b):
    return hashlib.sha256(b).hexdigest()

def identity(p):
    s = p.stat()
    return [s.st_dev, s.st_ino, s.st_mode, s.st_nlink, s.st_size, s.st_mtime_ns, s.st_ctime_ns]

def read(p):
    assert p.is_relative_to(C) and p.resolve() == p
    before = identity(p)
    b = p.read_bytes()
    assert identity(p) == before and before[3] == 1
    return b

def row(p):
    b = read(p)
    return dict(path=str(p.relative_to(R)), bytes=len(b), sha256=sha(b))

def write(p, value):
    with p.open('xb') as f:
        f.write((json.dumps(value, indent=2, sort_keys=True) + '\n').encode())

def verify_inputs(checks):
    for name, r in checks['checked_inputs'].items():
        p = Path(name)
        assert identity(p) == r['identity']
        b = read(p)
        assert len(b) == r['bytes'] and sha(b) == r['sha256']

def main():
    checks_path = O / 'checks.json'
    checks_raw = read(checks_path)
    assert sha(checks_raw) == '08a6c173b666d3ce11fea769f2abf2f82840f21f3987c67257246866864ffd88'
    checks = json.loads(checks_raw)
    verify_inputs(checks)
    doc = C / 'NATIVE_EXPLICIT_THEOREM_AUDIT_INDEPENDENT_SOURCE_REVIEW_V1.md'
    source_spec = C / 'native-explicit-theorem-audit-source-spec-v1.json'
    spec = json.loads(read(source_spec))
    original = E / 'native-explicit-header-census-v1/sources/conagua/vendor/con-leche/ConLeche/MainTheorem.lean'
    original_text = read(original).decode()
    alias = R / spec['alias_candidate']['path']
    alias_text = read(alias).decode()
    comparisons = []
    for old, new in [('model_exists', 'model_exists_checked'), ('no_False_declaration', 'no_False_declaration_checked')]:
        original_statement = original_text.split('theorem ' + old + ' ', 1)[1].split(' := by', 1)[0]
        alias_statement = alias_text.split('theorem ' + new + ' ', 1)[1].split(' :=\n  @ConLeche.', 1)[0]
        assert original_statement.replace('[SetTheory V]', '[inst : SetTheory V]') == alias_statement
        comparisons.append(dict(original=old, alias=new,
            original_statement_sha256=sha(original_statement.encode()),
            alias_statement_sha256=sha(alias_statement.encode()),
            equal_after_only_explicit_instance_binder_source_rename=True,
            elaborated_type_comparison=False))
    supplemental = dict(schema='native_explicit_theorem_audit_independent_alias_source_comparison_v1',
        original=row(original), alias=row(alias), comparisons=comparisons,
        proof_acceptance=False, runtime_acceptance=False, full_port_complete=False)
    write(O / 'alias-source-comparison.json', supplemental)
    positive = sum(x['result'] == 'passed' for x in checks['independent_cases'])
    negative = sum(x['result'] == 'rejected' for x in checks['independent_cases'])
    review = dict(
        schema='native_explicit_theorem_audit_independent_source_review_v1',
        reviewer='/root/persistent_promotion', author_role_disjoint=True,
        disposition='clear_within_frozen_source_specification_scope', blocking_findings=[],
        source_specification_clear=True, document=row(doc), reviewed_source_specification=row(source_spec),
        reviewed_freeze=row(E / 'native-explicit-theorem-audit-source-v1/source-freeze.json'),
        reviewed_manifest=row(E / 'native-explicit-theorem-audit-source-v1/manifest.json'),
        checks=row(checks_path), alias_source_comparison=row(O / 'alias-source-comparison.json'),
        retained_input_count=3375, author_input_pins=3343, author_packet_members=70, source_spans=65,
        author_pure_fixtures_replayed=120, independent_positive_cases=positive, independent_negative_cases=negative,
        independent_graph_oracle_and_cycle_permutations=True,
        retained_commit_tree_blob_hashes_recomputed=True, actual_Git_invocation=False,
        distributed_Lean_authority='historical_distribution_inventory_not_independent_Git_identity',
        current_snapshot_identities_and_bytes_rechecked=True,
        historical_original_source_identities_reobserved=False,
        all_checked_inputs={str(Path(k).relative_to(R)): dict(sha256=v['sha256'], bytes=v['bytes'])
            for k, v in checks['checked_inputs'].items()},
        exact_alias_source_statements_compared=True, exact_imports=spec['alias_candidate']['direct_imports'],
        alias_candidate_sha256=spec['alias_candidate']['sha256'], alias_non_module=True,
        raw_alpha_and_kernel_definitional_equality_kept_distinct=True,
        stock_cached_axioms_not_independent_raw_proof_evidence=True,
        transitive_private_proof_bodies_required=True,
        initializer_getters_not_complete_inventory=True,
        final_csimp_map_not_complete_historical_compiler_phase_inventory=True,
        partial_fixture_helper_limits=checks['partial_fixture_helper_limits'],
        helper_limits_are_nonblocking_only_with_separate_specification_obligations=True,
        author_acknowledged_partial_fixture_helper_limits=True,
        complete_transport_schema_emitter_consumer_implemented=False,
        reviewer_fixture_development_failure_preserved=True,
        failed_fixture_was_candidate_failure=False,
        existing_projection=row(C / 'native-explicit-target-projection-source-v1.json'),
        projection_or_candidate_freeze_changed=False,
        future_E7_delta=dict(required=True, audit_candidate_sha256=spec['alias_candidate']['sha256'],
            non_module_full_transitive_private_and_IR_mode=True,
            direct_imports=spec['alias_candidate']['direct_imports'],
            local_and_installed_dependency_and_companion_closure='open',
            native_provider_resolution='open', complete_module_count=None),
        open_gates=[
            'complete_transport_object_grammar_and_consumer', 'Lean_emitter_and_alias_elaboration',
            'exact_universe_lists_and_alias_domains_BinderInfo_in_combined_validator',
            'full_private_E7_source_artifact_and_provider_closure', 'actual_raw_proof_body_graph_and_kernel_judgments',
            'complete_source_IR_native_initializer_inventory_and_order',
            'csimp_phase_history_and_all_compiler_replacement_correspondence',
            'PtrEq_erased_representation_and_compiled_callsite_correspondence',
            'actual_executable_library_loader_tool_source_correspondence',
            'effective_options_capabilities_resources_and_protected_tree_observation',
            'fresh_root_serial_and_launch_clearance', 'original_D_both_successful_default_audits',
            'end_to_end_Rocq_HOL_actual_x64_correspondence_and_final_audit'],
        next_bounded_scope_recommended_not_authorized=[
            'Separate reviewed source implementation of frozen emitter and complete closed transport consumer with compound refusal tests.',
            'Separate E7 source closure successor for the exact fixed audit file/import frame; no invented installed provider or closure count.'],
        actual_provider_artifact_or_toolchain_read=False, actual_process_archive_lock_or_job_operation=False,
        actual_proof_native_runtime_command=False, current_upstream_read=False,
        old_D_modified=False, old_D_satisfied=False, failed_default_reclassified=False,
        proof_acceptance=False, runtime_acceptance=False, resource_acceptance=False,
        compiled_trust_acceptance=False, implementation_authorized=False, execution_authorized=False,
        full_port_complete=False)
    review_path = C / 'native-explicit-theorem-audit-independent-source-review-v1.json'
    verify_inputs(checks)
    write(review_path, review)
    own = [review_path, doc, checks_path, O / 'alias-source-comparison.json',
        E / 'review-native-explicit-theorem-audit-source-spec-v1.py', Path(__file__).resolve(),
        E / 'native-explicit-theorem-audit-independent-fixture-attempt-v1/checker.py',
        E / 'native-explicit-theorem-audit-independent-fixture-attempt-v1/failure.json',
        E / 'native-explicit-theorem-audit-independent-fixture-attempt-v1/freezer-before-statement-boundary-repair.py',
        E / 'native-explicit-theorem-audit-independent-fixture-attempt-v1/statement-boundary-failure.json']
    manifest = dict(schema='native_explicit_theorem_audit_independent_source_manifest_v1',
        files={r['path']: {k: v for k, v in r.items() if k != 'path'} for r in map(row, own)},
        file_count=len(own), external_input_count=3375,
        external_inputs=review['checks'], all_inputs_rechecked=True,
        actual_acceptance=False, execution_authorization=False, full_port_complete=False)
    write(O / 'manifest.json', manifest)
    for name, r in manifest['files'].items():
        b = read(R / name)
        assert len(b) == r['bytes'] and sha(b) == r['sha256']
    verify_inputs(checks)
    print(json.dumps(dict(review=row(review_path), manifest=row(O / 'manifest.json'),
        document=row(doc), positive=positive, negative=negative), indent=2))

if __name__ == '__main__':
    main()
