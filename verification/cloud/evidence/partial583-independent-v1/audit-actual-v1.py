#!/usr/bin/env python3
"""Read-only independent verification of actual partial583 kernel evidence."""
from pathlib import Path
import datetime
import json
import re
import sys
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[4]
CLOUD = ROOT / 'verification/cloud'
OUT = Path(__file__).with_name('actual-review-v1.json')
assert not OUT.exists()
sys.path.insert(0, str(CLOUD))
import rocq_partial as partial

BUILD = Path('/workspace/.proof-native/linux-push-writer-partial583-v1')
PREFIX = Path('/workspace/.proof-native/opam/conleche-linux')
RESULT = BUILD / 'partial-result.json'
EXPECTED_RESULT = '66f46c735d8d13b1565851f8d26a5ce6fa25e976f2dcf450d5b5e37cc2102ec3'
PINS = {
    'rocq_partial.py': '5172bd4bfc24d8d70fcff0f4a0382ac4424b2a06a602edb71ac5de16b36ab271',
    'rocq_extend.py': 'd68c6f2a844f83e35fccb12ae2877a0035f6c9ec4de7c3344fe8f9a3676b5aaa',
    **partial.ext.FROZEN,
}
for name, expected in PINS.items():
    assert partial.sha(CLOUD / name) == expected, name
assert partial.sha(RESULT) == EXPECTED_RESULT
with patch.object(partial.linux_job, 'run', side_effect=AssertionError('Proof runner forbidden in independent actual review')), \
     patch.object(partial.linux_job.fcntl, 'flock', side_effect=AssertionError('Shared proof lock forbidden')), \
     patch.object(partial.linux_job.subprocess, 'Popen', side_effect=AssertionError('Child process forbidden')):
    certificate, preflight, info = partial.verify_certificate(RESULT, EXPECTED_RESULT, PREFIX)

origin = Path(info['build'])
plan = info['subset_plan']
original_plan = info['original_plan']
assert len(plan['modules']) == len(info['modules']) == 583
assert len(original_plan['modules']) == 879
expected_frontier = ['AguaLArenaNameStringSlices', 'AguaLFrontPoolFinish', 'AguaLFrontStrPutAllocation',
                     'AguaLFrontInputSlice', 'AguaLFrontStringNameFrame']
assert certificate['targets'] == preflight['targets'] == plan['targets'] == expected_frontier
names = set(plan['modules'])
assert names == {p.stem for p in (origin / 'compiled').glob('*.json')}
assert 'AguaLFrontStringCoreGrowth' not in names
assert not names.intersection(original_plan['targets'])
seen = set()
used = set()
for name in plan['order']:
    deps = set(plan['modules'][name]['imports'])
    assert deps <= seen
    seen.add(name)
    used.update(deps)
assert seen == names
assert [n for n in plan['order'] if n not in used] == expected_frontier
reached = set()
pending = list(expected_frontier)
while pending:
    name = pending.pop()
    if name not in reached:
        reached.add(name)
        pending.extend(plan['modules'][name]['imports'])
assert reached == names

# Independently compare copies with every actual origin source/object pair and
# receipt-bound marker, beyond simply accepting the strict gate's status.
copies = partial.ext.read(BUILD / 'copy-manifest.json')
objects = {}
for name in plan['order']:
    module = info['modules'][name]
    markerpath = origin / 'compiled' / (name + '.json')
    marker = partial.ext.read(markerpath)
    copypath = BUILD / 'copies' / (name + '.json')
    record = partial.ext.read(copypath)
    assert partial.sha(copypath) == copies[name]
    assert record['kind'] == 'partial_audit_verified_byte_copy_not_compilation'
    assert not record['proof_acceptance'] and not record['full_port_complete']
    assert record['original_identity_sha256'] == info['identity_sha256']
    assert partial.sha(markerpath) == record['original_marker_sha256'] == module['marker_sha256']
    assert record['original_compile_receipt'] == module['compile_receipt']
    assert record['original_compile_receipt']['receipt'] == marker['receipt']
    assert record['original_compile_receipt']['receipt_sha256'] == marker['receipt_sha256']
    for suffix, key in (('.v', 'source_sha256'), ('.vo', 'object_sha256')):
        assert partial.sha(origin / (name + suffix)) == partial.sha(BUILD / (name + suffix)) == module[key] == record[key]
    assert module['source_sha256'] == plan['modules'][name]['sha256']
    assert set(record['prerequisites']) == set(plan['modules'][name]['imports'])
    for dep, row in record['prerequisites'].items():
        assert row == {'source_sha256': info['modules'][dep]['source_sha256'],
                       'object_sha256': info['modules'][dep]['object_sha256'],
                       'compile_receipt_sha256': info['modules'][dep]['compile_receipt']['receipt_sha256']}
    objects[name] = {key: module[key] for key in ('source_sha256', 'object_sha256', 'marker_sha256')}
    objects[name]['compile_receipt_sha256'] = marker['receipt_sha256']
    objects[name]['copy_record_sha256'] = copies[name]

preservation_path = CLOUD / 'evidence/push-writer-v1-failure/root-preservation.json'
preservation = partial.ext.read(preservation_path)
assert preservation['successful_compiled_modules'] == 583
assert preservation['failed_target'] == 'AguaLFrontStringCoreGrowth' and not preservation['kernel_run']
for original, row in preservation['files'].items():
    assert partial.sha(ROOT / row['preserved']) == row['sha256']
    # The current working-tree repair is allowed to differ; all original build
    # sources and receipts must remain equal to the preserved failed generation.
    if Path(original).is_relative_to(origin):
        assert partial.sha(original) == row['sha256']
assert preservation['files'][str(origin / 'identity.json')]['sha256'] == certificate['origin_identity_sha256']
root_review_path = CLOUD / 'evidence/partial583-preflight-v1/root-review.json'
root_review = partial.ext.read(root_review_path)
assert root_review['preflight_sha256'] == certificate['preflight_sha256']
assert root_review['original_identity_sha256'] == certificate['origin_identity_sha256']
assert root_review['frontier_targets'] == expected_frontier

receipt_path = Path(certificate['kernel_receipt']['receipt'])
receipt = partial.ext.read(receipt_path)
assert partial.sha(receipt_path) == certificate['kernel_receipt']['receipt_sha256']
expected_command = [str(PREFIX / 'bin/coqchk'), '-silent', '-o', '-R', '.', 'ConLeche'] + ['ConLeche.' + n for n in expected_frontier]
assert receipt['command'] == expected_command and receipt['cwd'] == str(BUILD)
assert receipt['status'] == 'command_passed_not_proof_accepted' and receipt['exit_code'] == 0 and receipt['failure'] is None
assert receipt['inputs'] == {str(p.resolve()): partial.sha(p) for p in partial.kernel_inputs(BUILD, info)}
assert len(receipt['inputs']) == 1761 and receipt['expected_outputs'] == [] and receipt['outputs'] == {}
assert receipt['policy']['rss_cap_bytes'] == 4 * partial.linux_job.GIB
assert receipt['policy']['reserve_bytes'] == 7 * partial.linux_job.GIB
assert receipt['policy']['timeout_seconds'] == 3600
assert receipt['sampled_peak_group_rss_bytes'] < receipt['policy']['rss_cap_bytes']
assert receipt['minimum_headroom_bytes'] >= receipt['policy']['reserve_bytes']
assert receipt['elapsed_seconds'] < receipt['policy']['timeout_seconds']
assert not receipt['proof_acceptance'] and not receipt['full_port_complete']
log = receipt_path.with_name('command.log').read_text()
assert log.count('CONTEXT SUMMARY') == 1
summary = log.split('CONTEXT SUMMARY')[1]
for category in partial.ext.fresh.CATEGORIES:
    assert summary.count(category) == 1
    assert re.search(r'^\*\s*' + re.escape(category) + r'\s*<none>[ \t]*$', summary, re.M)
assert certificate['assumption_categories'] == {category: 'empty' for category in partial.ext.fresh.CATEGORIES}
assert not list(BUILD.glob('kernel-result-*.json')) and not list(origin.glob('kernel-result-*.json'))
assert partial.sha(RESULT) == EXPECTED_RESULT
for name, expected in PINS.items():
    assert partial.sha(CLOUD / name) == expected, name
report = {
    'status': 'actual_partial583_certificate_source_object_receipt_and_empty_assumptions_independently_verified',
    'reviewed_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'reviewer': '/root/worker_wait', 'review_script_sha256': partial.sha(__file__),
    'pinned_verifiers_sha256': PINS,
    'certificate': str(RESULT), 'certificate_sha256': EXPECTED_RESULT,
    'preflight_sha256': certificate['preflight_sha256'], 'origin_identity_sha256': certificate['origin_identity_sha256'],
    'root_preflight_review_sha256': partial.sha(root_review_path),
    'original_failure_preservation_sha256': partial.sha(preservation_path),
    'source_modules': 583, 'original_plan_modules': 879, 'frontier_targets': expected_frontier,
    'source_plan_sha256': certificate['source_plan_sha256'], 'copy_manifest_sha256': certificate['copy_manifest_sha256'],
    'original_full_staged_source_and_dependency_provenance_checked': True,
    'dependency_closed_subset_and_exact_frontier_independently_recomputed': True,
    'original_failed_stage_and_evidence_preserved': True,
    'failed_target_excluded': 'AguaLFrontStringCoreGrowth', 'original_requested_targets_certified': [],
    'all_source_object_copy_compilation_chains': objects,
    'origin_metadata_snapshots_verified': len(info['metadata']), 'origin_artifacts_verified': len(info['artifacts']),
    'complete_toolchain_inventory_entries': len(info['identity']['library_sha256']),
    'kernel_receipt_sha256': certificate['kernel_receipt']['receipt_sha256'],
    'kernel_log_sha256': partial.sha(receipt_path.with_name('command.log')),
    'kernel_command': expected_command, 'kernel_input_files': len(receipt['inputs']),
    'assumption_categories': certificate['assumption_categories'],
    'elapsed_seconds': receipt['elapsed_seconds'], 'sampled_peak_group_rss_bytes': receipt['sampled_peak_group_rss_bytes'],
    'minimum_headroom_bytes': receipt['minimum_headroom_bytes'], 'policy': receipt['policy'],
    'review_was_read_only': True, 'proof_tool_or_shared_lock_used_by_reviewer': False,
    'proof_acceptance': False, 'full_port_complete': False,
    'scope': 'New recursive kernel certification of exactly583 preserved successful modules only; no original full879-plan success, failed-writer theorem, new source/native correspondence, or full-port claim',
}
OUT.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({k: report[k] for k in ('status', 'source_modules', 'original_plan_modules', 'origin_metadata_snapshots_verified', 'origin_artifacts_verified', 'complete_toolchain_inventory_entries', 'elapsed_seconds', 'sampled_peak_group_rss_bytes')}))
