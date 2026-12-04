#!/usr/bin/env python3
"""Exclusive source-map preparation; no compiler, kernel, or shared lock."""
import datetime
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[4]
CLOUD = ROOT / 'verification/cloud'
sys.path.insert(0, str(CLOUD))
import rocq_dependencies as dependencies
import rocq_extend as extension
import rocq_extend_partial_v2 as driver

def sha(path):
    with Path(path).open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()

def read(path):
    return json.loads(Path(path).read_text())

def emit(path, value):
    driver.partial.write_json(path, value)

def main():
    expected_driver = '95339854a97714c1f73dcca505cc7e9b82292974430698afa93e1e597dd11023'
    assert sha(CLOUD / 'rocq_extend_partial_v2.py') == expected_driver
    old_path = CLOUD / 'typed-string-followon11-linux-dependencies-v1.json'
    old_pins_path = CLOUD / 'typed-string-followon11-linux-source-pins-v1.json'
    assert sha(old_path) == 'd69e42c626ce7f5c5cffe3c44caccb4557c21761eb8bed840a1ae15491c33798'
    assert sha(old_pins_path) == 'f00754239c6005d4ec04592b2bf9e293d163f8e6bbe33656965df89e1d5f6f47'
    preserved = {str(p.relative_to(ROOT)): sha(p) for p in [
        old_path, old_pins_path, CLOUD / 'typed-string-followon-linux-preparation-v1.json',
        CLOUD / 'typed-string-followon-freeze-v1.json',
        CLOUD / 'intern5-linux-independent-source-review-v1.json',
        CLOUD / 'pending-caller-promotion-linux-review-v1.json',
        CLOUD / 'writer-core-growth-repair-independent-review-v2.json',
        CLOUD / 'push-writer-repair-linux-dependencies-v2.json',
        CLOUD / 'push-writer-repair-linux-source-pins-v2.json',
        CLOUD / 'rocq_extend_partial_v2.py', CLOUD / 'rocq_extend_partial.py',
        CLOUD / 'rocq_extend.py', CLOUD / 'rocq_partial.py', CLOUD / 'rocq_fresh.py',
        CLOUD / 'rocq_dependencies.py', CLOUD / 'linux_job.py']}
    old = read(old_path)
    plan = dependencies.plan(old['targets'], extra_roots=[Path('/workspace/.proof-native/linux-generated')])
    extension.validate_plan(plan)
    assert old['targets'] == plan['targets'] and old['order'] == plan['order']
    assert set(old['modules']) == set(plan['modules']) and len(plan['modules']) == 1216
    changed = [name for name in plan['order'] if old['modules'][name] != plan['modules'][name]]
    assert changed == ['AguaLFrontStringCoreGrowth']
    changed_name = changed[0]
    assert old['modules'][changed_name]['sha256'] == '45acc526fa88aa6b303978c65d4a50da5b13b67bba439e4c6db9dd34d2d6f6f7'
    assert plan['modules'][changed_name]['sha256'] == driver.EXCEPTION['source_sha256']
    assert old['modules'][changed_name]['imports'] == plan['modules'][changed_name]['imports']
    assert old['modules'][changed_name]['path'] == plan['modules'][changed_name]['path']
    pins = {n: row['sha256'] for n, row in plan['modules'].items()}
    target_pins = read(old_pins_path)
    assert set(target_pins) == set(plan['targets'])
    assert all(pins[n] == value for n, value in target_pins.items())
    # Frozen historical provenance accepts every unchanged source. The exact
    # CoreGrowth replacement is separately justified by its frozen repair review.
    provenance = extension.fresh.source_provenance(
        {n: row for n, row in plan['modules'].items() if n != changed_name}, old_pins_path)
    for n, row in plan['modules'].items():
        path = ROOT / row['path']
        assert sha(path) == row['sha256']
        assert dependencies.imports(path) == row['imports']
    checkpoint = read(ROOT / 'verification/x64/checker-typed-name-string-projection-checkpoint.json')
    accepted = {n: row['source_sha256'] for n, row in {**checkpoint['dependencies'], **checkpoint['targets']}.items()}
    baseline = [n for n in plan['order'] if accepted.get(n) == pins[n]]
    pending = [n for n in plan['order'] if n not in baseline]
    assert len(baseline) == 1199 and len(pending) == 17
    prior879 = read(CLOUD / 'push-writer-repair-linux-dependencies-v2.json')
    shared = set(prior879['modules']) & set(plan['modules'])
    assert all(prior879['modules'][n] == plan['modules'][n] for n in shared)
    certificate_path = Path('/workspace/.proof-native/linux-push-writer-partial583-v1/partial-result.json')
    certificate_sha = '66f46c735d8d13b1565851f8d26a5ce6fa25e976f2dcf450d5b5e37cc2102ec3'
    prefix = Path('/workspace/.proof-native/opam/conleche-linux')
    origin = driver.verify_origin(certificate_path, certificate_sha, prefix)
    reuse = extension.select_reuse(origin['modules'], plan)
    assert len(reuse) == 583 and set(reuse) == set(origin['modules'])
    elapsed = sum(read(origin['modules'][n]['original_compile_receipt']['receipt'])['elapsed_seconds'] for n in reuse)
    plan_path = CLOUD / 'typed-string-followon11-linux-dependencies-v2.json'
    pins_path = CLOUD / 'typed-string-followon11-linux-source-pins-v2.json'
    emit(plan_path, plan)
    emit(pins_path, pins)
    for path, digest in preserved.items():
        assert sha(ROOT / path) == digest
    report = {
        'schema': 'typed_string_followon_source_preparation_v2',
        'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'status': 'source_maps_prepared_execution_gate_closed',
        'ready': False, 'proof_acceptance': False, 'full_port_complete': False,
        'executed_compiler_or_kernel': False,
        'preserved_inputs': preserved,
        'plan': {'path': str(plan_path.relative_to(ROOT)), 'sha256': sha(plan_path),
                 'module_count': len(plan['modules']), 'target_count': len(plan['targets']),
                 'targets': plan['targets'], 'local_import_edges': sum(len(row['imports']) for row in plan['modules'].values()),
                 'generated_sources': sum(Path(row['path']).is_absolute() for row in plan['modules'].values())},
        'complete_source_pins': {'path': str(pins_path.relative_to(ROOT)), 'sha256': sha(pins_path), 'count': len(pins),
                                'scope': 'complete reviewed-source map; no correspondence acceptance or historical-object permission'},
        'sole_source_change': {'module': changed_name, 'previous_sha256': old['modules'][changed_name]['sha256'],
                              'repaired_sha256': pins[changed_name], 'imports_and_path_unchanged': True},
        'eleven_target_pins_unchanged': target_pins,
        'all_target_order_dependency_edges_unchanged': True,
        'historically_accepted_source_hash_matches': len(baseline),
        'pending_source_modules': pending,
        'unchanged_source_provenance': provenance,
        'comparison_to_repaired879': {'shared_modules': len(shared), 'shared_source_rows_exact': True,
                                     'additional_modules': len(set(plan['modules']) - shared),
                                     'prior_only_modules': sorted(set(prior879['modules']) - shared)},
        'gate': {'open': False, 'kernel_result_assumed': False,
                 'requires': ['Current repaired879 actual whole-target recursive kernel audit passes.',
                              'Independent actual receipt/source/correspondence review confirms its narrow scope.',
                              'Independent new1216 source-map review and coordinator assigns exclusive slot.',
                              'Same partial583 certificate still verifies; live headroom admission succeeds.'],
                 'scope': 'scheduling metadata; does not alter runner acceptance rules'},
        'recommended_existing_driver_route': {
            'driver': 'verification/cloud/rocq_extend_partial_v2.py', 'driver_sha256': expected_driver,
            'origin': str(certificate_path), 'origin_sha256': certificate_sha,
            'strict_origin_verified_readonly_during_preparation': True,
            'reused_modules': len(reuse), 'compiled_modules_if_scheduled': len(plan['modules']) - len(reuse),
            'whole_recursive_kernel_modules': len(plan['modules']),
            'recorded_original_compile_seconds_avoided': elapsed,
            'seconds_are_observed_prior_elapsed_not_a_runtime_forecast': True,
            'no_879_extension_objects_reused': True,
            'resource_contract': driver.resource_contract(),
            'prepared_command_not_run': ['python3', 'verification/cloud/rocq_extend_partial_v2.py',
                '--partial-result', str(certificate_path), '--partial-result-sha256', certificate_sha,
                '--plan', str(plan_path), '--source-pins', str(pins_path), '--prefix', str(prefix),
                '--build', '/workspace/.proof-native/linux-typed-string-followon11-v2',
                '--source-root', '/workspace/.proof-native/linux-generated']},
        'reuse_route_comparison': {
            'fresh_compile_all': 1216,
            'existing_certified_partial_parent': {'reuse': 583, 'compile': 633},
            'hypothetical_future_verified879_extension_parent': {'reuse': 878, 'compile': 338,
                                                               'implemented_or_authorized': False},
            'recommendation': 'Use existing953 driver and actual partial583 parent; avoid another certificate/driver for 295 additional reusable objects.',
            'fresh_b640_is_not_compatible_with_repaired_source_pin': True,
            'reason': 'Frozen fresh provenance rejects a conflicting historical CoreGrowth source hash and retains384MiB; do not weaken it.'},
        'remaining_scope': read(CLOUD / 'typed-string-followon-linux-preparation-v1.json')['scope_limits'],
    }
    emit(CLOUD / 'typed-string-followon-linux-preparation-v2.json', report)
    print(json.dumps({'plan_sha256': sha(plan_path), 'complete_pins_sha256': sha(pins_path),
                      'report_sha256': sha(CLOUD / 'typed-string-followon-linux-preparation-v2.json'),
                      'modules': len(plan['modules']), 'reuse': len(reuse), 'compile_if_scheduled': len(plan['modules']) - len(reuse),
                      'ready': False}, indent=2))

if __name__ == '__main__':
    main()
