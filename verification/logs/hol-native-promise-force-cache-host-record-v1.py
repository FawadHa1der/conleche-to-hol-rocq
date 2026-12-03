"""Record the reviewed cache3 result only; no compiler, proof, process or Git action."""
from pathlib import Path
import argparse, copy, datetime, hashlib, json, stat

R = Path(__file__).resolve().parents[2]
L = R / 'verification/logs'
def data(path):
    path = Path(path)
    assert stat.S_ISREG(path.lstat().st_mode), path
    return path.read_bytes()
def sha(path): return hashlib.sha256(data(path)).hexdigest()
def load(path): return json.loads(data(path))
def pin(path, expected): assert sha(path) == expected, path

parser = argparse.ArgumentParser()
parser.add_argument('--apply', action='store_true')
parser.add_argument('--output', type=Path, required=True)
args = parser.parse_args()
assert not args.output.exists()
proposal = L / 'hol-native-promise-force-cache-save-proposal-v1.json'
pin(proposal, 'a5ecb53be0286634f5f6ac1fb142c6f4183fa189af105b3279bfad8c1bbbaca3')
p = load(proposal)
assert p['observed_head'] == '440caff8862310cd4b04aea283c2eca2cf2cbf5e'
assert p['file_count'] == len(p['files']) == 93 and not p['full_port_complete']
paths = {}
for row in p['files']:
    assert (R / row['path']) == Path(row['absolute_path'])
    pin(R / row['path'], row['sha256'])
    assert len(data(R / row['path'])) == row['bytes']
    assert Path(row['path']).suffix not in ['.cmo', '.cmi', '.vo', '.vos', '.vok']
    paths[row['path']] = row['sha256']
assert len(paths) == 93 and sum(x['bytes'] for x in p['files']) == p['total_bytes'] == 1380796
pin(p['runtime_archive']['path'], p['runtime_archive']['sha256'])
archive = load(p['runtime_archive']['path'])
for row in archive['files']:
    pin(row['original'], row['sha256']); pin(row['path'], row['sha256'])
for row in p['binary_objects_retained_at_original_paths']: pin(row['path'], row['sha256'])
for row in p['excluded_nonregular_content_not_read']:
    assert row['content_not_read'] and stat.S_ISFIFO(Path(row['path']).lstat().st_mode)
endpoint = Path('/tmp/hol-native-promise-force-cache-endpoint-root-resumed-review-v1.json')
pin(endpoint, p['endpoint_root_report_expected_sha256'])
assert sha(endpoint) == '2e3ededfd2ce5b772798eccec6e858ba65ee9b64688f9f150681de5f7b9472a4'
ep = load(endpoint)
assert ep['closed_exports'] == ep['source_axioms'] == 3 and ep['baseline_units'] == 441
assert ep['current_parent_review']['native_count'] == 17
assert ep['exact3_expected_conclusion_audit'] and ep['exact3_source_axiom_audit']
assert ep['raw_free_variable_review']['nonclosed_exports'] == []
copy_to = L / 'hol-native-promise-force-cache-root-endpoint-review.json'
assert not copy_to.exists()
pin(p['proposed_record']['path'], p['proposed_record']['sha256'])
record = load(p['proposed_record']['path'])
assert (R / record['accepted_source_candidate']['path']).resolve() == Path(p['accepted_source_candidate']['path']).resolve()
assert record['accepted_source_candidate']['sha256'] == p['accepted_source_candidate']['sha256']
assert record['accepted_source_candidate']['sha256'] == '1980552bdb11d061a2dc8bb2f028cc4dbb647e4618a4690b804e1352341b9d81'
for f in [proposal, Path(__file__).resolve()]: paths[str(f.relative_to(R))] = sha(f)
paths[str(copy_to.relative_to(R))] = sha(endpoint)
old = load(R / 'verification/RESULTS.json')
assert not old['full_port_complete']
assert old['current_checked_boundaries']['rocq_main'] == 'logs/rocq-parallel-selected-record-call-closure-checkpoint.json'
assert old['current_checked_boundaries']['x64_literal_checker'] == 'x64/checker-install-reset-trace-checkpoint.json'
oldpins = {}
for bucket in ['latest_source_sha256', 'latest_hol_source_sha256']:
    for path, digest in old[bucket].items():
        assert path not in oldpins or oldpins[path] == digest
        oldpins[path] = digest
for path, digest in oldpins.items(): pin(R / path, digest)
new = copy.deepcopy(old)
key = record['suggested_key']; assert key == 'hol_native_promise_force_cache'
assert key not in new['latest_checks'] and key not in new['current_checked_boundaries']
for bucket in ['latest_source_sha256', 'latest_hol_source_sha256']:
    for path, digest in paths.items():
        assert path not in new[bucket] or new[bucket][path] == digest
    new[bucket].update(paths)
new['latest_checks'][key] = dict(record['suggested_latest_check'],
    accepted_source=record['accepted_source_candidate'], compiled_module=record['compiled_module'],
    closed_exports=3, independent_root_endpoint_sha256=sha(endpoint))
new['current_checked_boundaries'][key] = record['suggested_latest_check']['manifest']
new['recorded_utc'] = datetime.datetime.now(datetime.timezone.utc).isoformat()
rollback = copy.deepcopy(new); rollback['recorded_utc'] = old['recorded_utc']
del rollback['latest_checks'][key]; del rollback['current_checked_boundaries'][key]
for bucket in ['latest_source_sha256', 'latest_hol_source_sha256']: rollback[bucket] = old[bucket]
assert rollback == old
status = data(R / 'verification/STATUS.md').decode()
old_sentence = 'The three-theorem cache-composition draft remains uncompiled.'
new_sentence = 'At this force checkpoint, the three-theorem cache-composition draft was uncompiled; its checked result is recorded below.'
assert status.count(old_sentence) == 1
paragraph = ('HOL force cache: Three closed exports passed actual proof execution and independent root endpoint review, including a fresh readback after the agent interruption. '
    + record['suggested_latest_check']['scope'] + ' The exact executed source is `hol-light/source_actual_promise_force_cache_typed.ml`, compiled as `Source_actual_promise_force_cache`. '
    'The proof took 0.64 seconds with a sampled peak of 46,688 KiB. Source/control/proof admission thresholds remain 3/3/4 GiB; the 1 GiB new-process-group cap, 2 GiB live reserve and 20% floor are unchanged. '
    'Seventeen native proof parents were independently revalidated; the 48 Linux identities remain terminal historical. GraphRecKit and unrestricted HOL inductive/declaration-fold integration remain separate obligations. '
    'Evidence: `logs/hol-native-promise-force-cache-root-endpoint-review.json`.\n\n')
marker = '## Remaining completion boundaries\n'
assert status.count(marker) == 1 and 'HOL force cache:' not in status
newstatus = status.replace(old_sentence, new_sentence, 1).replace(marker, paragraph + marker, 1)
assert newstatus.replace(paragraph, '', 1).replace(new_sentence, old_sentence, 1) == status
outputs = {'verification/RESULTS.json': (json.dumps(new, indent=2) + '\n').encode(),
           'verification/STATUS.md': newstatus.encode(), str(copy_to.relative_to(R)): data(endpoint)}
expected = dict(paths, **{path:hashlib.sha256(value).hexdigest() for path,value in outputs.items()})
report = dict(status='applied_host_record_no_Git' if args.apply else 'validated_host_record_no_shared_writes',
    required_head=p['observed_head'], exact_stage_sha256=expected, exact_stage_paths=sorted(expected),
    root_endpoint_sha256=sha(endpoint), old_index_pins_verified=len(oldpins), current_main_modules=4432,
    current_x64_modules=5556, closed_cache_exports=3, source_axioms=3,
    no_compiler_proof_process_or_git_action=True, full_port_complete=False)
if args.apply:
    for path, value in outputs.items(): (R / path).write_bytes(value)
    for path, digest in expected.items(): pin(R / path, digest)
args.output.write_text(json.dumps(report, indent=2) + '\n')
print(report['status'], 'exact_paths', len(expected), 'existing_pins', len(oldpins))
