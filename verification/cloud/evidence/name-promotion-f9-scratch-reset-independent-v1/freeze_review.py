"""Freeze the independent source-design review without dereferencing actual artifacts."""
from pathlib import Path
import datetime
import hashlib
import json

ROOT = Path('/workspace/conleche-to-hol-rocq')
C = ROOT / 'verification/cloud'
OUT = Path(__file__).resolve().parent
CHECKED = {}

def bind(path, expected=None):
    path = Path(path)
    if not path.is_absolute(): path = ROOT / path
    assert path.is_relative_to(ROOT) and path.resolve(strict=True) == path
    assert path.suffix in ('.v', '.lean', '.json', '.md', '.py')
    raw = path.read_bytes(); sha = hashlib.sha256(raw).hexdigest()
    assert expected is None or sha == expected, str(path)
    assert str(path) not in CHECKED or CHECKED[str(path)] == sha
    CHECKED[str(path)] = sha
    return dict(path=str(path.relative_to(ROOT)), bytes=len(raw), sha256=sha)

def load(path, expected=None):
    ref = bind(path, expected)
    return json.loads((ROOT / ref['path']).read_bytes())

def save(path, value):
    raw = (json.dumps(value, indent=2, sort_keys=True, ensure_ascii=False, allow_nan=False) + '\n').encode()
    with path.open('xb') as stream: stream.write(raw)
    return dict(path=str(path.relative_to(ROOT)), bytes=len(raw), sha256=hashlib.sha256(raw).hexdigest())

def main():
    pins = load(OUT / 'input-pins.json', '569f5221b9c2fe68e3d42a2ec8f2da288a5540e9a701dd1d21cd568a40b79891')
    for path, row in pins['files'].items(): bind(path, row['sha256'])
    checks = load(OUT / 'finite-checks.json', 'd9f1b1deb83a7086c5aaff3ad1b16e5e2362aec751e9b6ab086b1c191774e001')
    assert (checks['author_input_pins_checked'], checks['author_source_spans_checked'], checks['upstream_capture_copies_checked']) == (47, 74, 9)
    assert checks['pure_boundary_case_count'] == 32 and checks['mismatches'] == []
    assert all(row['passed'] for row in checks['pure_boundary_cases'])
    exact = load(OUT / 'exact-source-check-tool-result.json')
    assert exact['invocation']['tool_result']['exit_code'] == 0
    for path in sorted(OUT.iterdir()): assert path.is_file(); bind(path)
    document = bind(C / 'NAME_PROMOTION_F9_SCRATCH_RESET_INDEPENDENT_REVIEW_V1.md')
    record = dict(schema='name_promotion_f9_scratch_reset_independent_source_review_v1',
        reviewer='/root/native_transport_route_recovery',
        recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
        status='bounded_source_design_review_passed_pending_root_decision',
        author_report=bind(C / 'name-promotion-f9-scratch-reset-recon-v1.json',
            '43d11c8b411a2c706a87bb6ab5f6ff063be5dfa08eadf05bd1d4c9b1ad44c56e'),
        author_manifest=bind(C / 'evidence/name-promotion-f9-scratch-reset-recon-v1/manifest.json',
            '1badd8179f3d3f7f005e1b43946c3f2770b300a2d801d4e2b4cc2d2dfc2eb143'),
        author_freeze=bind(C / 'evidence/name-promotion-f9-scratch-reset-recon-v1/freeze.json',
            'b34a87ff806bd968edbe16d43f376b444f8f2499b961c021aebcc2a802170e15'),
        document=document, finite_checks=bind(OUT / 'finite-checks.json'),
        author_clarification=bind(OUT / 'author-clarification.json'),
        exact_source_check_tool_result=bind(OUT / 'exact-source-check-tool-result.json'),
        source_design_review_passed=True, blocking_findings=[],
        recommended_root_action='Authorize only a separately frozen bounded scratch_reset(0) source implementation with the recorded mandatory constraints; no runtime launch or proof acceptance.',
        checked_files=CHECKED, checked_inputs=len(CHECKED),
        author_pins_verified=47, exact_source_spans_verified=74, retained_upstream_copies_verified=9,
        selected_accepted_baseline_source_hash_matches=13, pure_boundary_cases=32,
        current_F8_source_only=True, accepted_push_writer879_distinct_from_F8_879=True,
        both_SCB_branches_and_final_wrap_step_required=True,
        actual_PT0_restore_and_persistent_slice_transport_required=True,
        source_exact_nineteen_blocks_required_but_only_three_name_layouts_available=True,
        additional_other_sixteen_layout_premises_not_authorized=True,
        old_memo_soundness_and_PoolSlKeep_not_preserved_in_general=True,
        full_twelve_clause_NWF_and_persistent_denotation_target_unchanged=True,
        no_postcondition_callbacks_or_guessed_reset_relation_as_initial_premises=True,
        front_reset_and_temporary_level_reset_distinct=True,
        original_descriptors_artifacts_receipts_archives_or_providers_reopened=False,
        actual_compiler_or_kernel_execution=False, proof_sources_modified=False,
        actual_F9_correspondence_proved=False, actual_global_reachability_proved=False,
        current_F8_compiled_or_kernel_accepted=False,
        implementation_authorization=False, execution_authorization=False,
        proof_acceptance=False, runtime_acceptance=False, resource_acceptance=False,
        ready=False, full_port_complete=False)
    candidate = save(C / 'name-promotion-f9-scratch-reset-independent-source-review-v1.json', record)
    files = {}
    for path in [ROOT / candidate['path'], ROOT / document['path'], *sorted(OUT.iterdir())]:
        ref = bind(path); files[ref['path']] = dict(bytes=ref['bytes'], sha256=ref['sha256'])
    manifest = save(OUT / 'manifest.json', dict(schema='name_promotion_f9_independent_manifest_v1',
        files=files, paths_relative_to='repository_root', source_only=True,
        proof_acceptance=False, full_port_complete=False))
    freeze = save(OUT / 'freeze.json', dict(schema='name_promotion_f9_independent_freeze_v1',
        report=candidate, manifest=manifest, source_only=True, execution_authorization=False,
        proof_acceptance=False, full_port_complete=False))
    print(json.dumps(dict(report=candidate['sha256'], manifest=manifest['sha256'], freeze=freeze['sha256'],
        checked_inputs=record['checked_inputs'], author_pins=47, spans=74, copies=9, boundary_cases=32,
        source_design_review_passed=True, proof_acceptance=False, full_port_complete=False)))

if __name__ == '__main__': main()
