"""Record the independently checked Main4440 boundary; no proof or Git operation."""
from pathlib import Path
import argparse, copy, datetime, hashlib, json, re
R = Path(__file__).resolve().parents[2]
W = R.parent
L = R / 'verification/logs'
S = 'rocq-parallel-worker-claim-machine'
def sha(path): return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def load(path): return json.loads(Path(path).read_text())
def pin(path, digest): assert sha(path) == digest, path
def encoded(value): return (json.dumps(value, indent=2) + '\n').encode()
ap = argparse.ArgumentParser(); ap.add_argument('--apply', action='store_true'); ap.add_argument('--output', type=Path, required=True)
a = ap.parse_args(); assert not a.output.exists()
P = L / (S + '-native-audit-proposal-v1.json')
pin(P, '51c67f769090abf35e0d7a147fd7b3c0fe79d1bfbf7844fc2c0849feceea86e1'); p = load(P)
rawpath = Path(p['audit_receipt']); pin(rawpath, 'f4573be5c414e5d10fbe28f364faddacca0b52266bcb9257f6181e3d03ba57f8'); raw = load(rawpath)
priorpath = R / p['prior_checkpoint']; pin(priorpath, '3a4fc36e6d7d9c6ca8f08adf9a8fc95060df5040152059c6b39628d75b5738f0'); prior = load(priorpath)
assert raw['exit_code'] == 0 and raw['checker_exited_and_reaped'] and raw['all_four_assumption_categories_empty']
assert not raw['resource_stop'] and raw['monitor_error'] is None
assert raw['new_objects'] == p['new_objects'] == load(p['audited_objects_output'])
assert raw['command'] == p['command'] and raw['environment'] == p['native_environment'] and raw['guards'] == p['guards']
assert raw['proposal_sha256'] == sha(P) and raw['helper_sha256'] == p['helper_sha256'] == sha(p['helper'])
pin(R / raw['kernel_log'], raw['kernel_log_sha256'])
assert raw['kernel_log_sha256'] == '68a0a1dd226a4b846221d4c307990a7a7cb475eea67f9a0a2aa98cd96669e349'
log = (R / raw['kernel_log']).read_text()
for label in ['Axioms:', 'Constants/Inductives relying on type-in-type:', 'Constants/Inductives relying on unsafe (co)fixpoints:', 'Inductives whose positivity is assumed:']:
    assert re.search(re.escape(label) + r'\s*<none>', log)
assert not re.search(r'(^|\n)(?:Error:|Fatal error:|RESOURCE STOP|MONITOR ERROR)', log)
assert (raw['seconds'], raw['peak_rss_kib'], raw['minimum_host_memory_free_percentage']) == (21.99, 3097392, 79)
review = Path('/tmp/rocq-parallel-worker-claim-machine-root-preaudit-review-v1.json')
pin(review, '7242fc5e5472f49177126a1a1953a24af5d81ee0294ab49f8b0006bbbbbdd4c7')
reviewcopy = L / (S + '-root-preaudit-review-v1.json'); assert not reviewcopy.exists()
objects = {**prior['objects'], **p['new_objects']}; assert len(prior['objects']) == 4432 and len(objects) == 4440
for name, pair in objects.items():
    pin(R / 'rocq' / (name + '.v'), pair['source_sha256'])
    for ext, key in [('.v', 'source_sha256'), ('.vo', 'object_sha256')]: pin(W / '.proof-native/build' / (name + ext), pair[key])
for name, pair in p['new_objects'].items():
    for ext, key in [('.v', 'source_sha256'), ('.vo', 'object_sha256')]: pin(Path(p['successful_source_object_snapshot']) / (name + ext), pair[key])
oldlib = '/usr/lib/aarch64-linux-gnu/ocaml/5.4.1/coq/'
assert len(prior['installed_library_inventory']) == 703
for path, digest in prior['installed_library_inventory'].items():
    assert path.startswith(oldlib); pin(W / '.proof-native/linux-coqlib' / path[len(oldlib):], digest)
paths = dict(p['evidence_files'])
for path in [P, rawpath, Path(p['audited_objects_output']), R / raw['kernel_log'], Path(p['helper']), Path(p['metadata_generator']),
             L / (S + '-native-preaudit-review-v1.py'), Path(__file__).resolve(),
             *sorted(L.glob(S + '-continuation-root-review-v*.json'))]: paths[str(path.relative_to(R))] = sha(path)
for path, digest in paths.items(): pin(R / path, digest)
paths[str(reviewcopy.relative_to(R))] = sha(review)
mods = p['new_modules']; assert len(mods) == 8
for name in mods: paths['rocq/' + name + '.v'] = objects[name]['source_sha256']
old = load(R / 'verification/RESULTS.json')
assert not old['full_port_complete'] and old['current_checked_boundaries']['rocq_main'] == p['prior_checkpoint'].removeprefix('verification/')
assert old['current_checked_boundaries']['x64_literal_checker'] == 'x64/checker-install-reset-trace-checkpoint.json'
assert old['current_checked_boundaries']['hol_native_promise_force_cache'] == 'logs/hol-native-promise-force-cache-root-endpoint-review.json'
for path, digest in old['latest_source_sha256'].items(): pin(R / path, digest)
for path in ['rocq/verify.sh', 'rocq/_CoqProject']: pin(R / path, prior['files'][path])
verify = (R / 'rocq/verify.sh').read_text()
needle = 'coqc -R . ConLeche SourcePromiseSelectedRecordCall.v\n'; assert verify.count(needle) == 1
verify = verify.replace(needle, needle + ''.join('coqc -R . ConLeche ' + name + '.v\n' for name in mods))
needle = '  ConLeche.SourcePromiseSelectedRecordCall\n'; assert verify.count(needle) == 1
verify = verify.replace(needle, needle.rstrip('\n') + ' \\\n' + ''.join('  ConLeche.' + name + (' \\\n' if i < len(mods) - 1 else '\n') for i, name in enumerate(mods)))
project = (R / 'rocq/_CoqProject').read_text().rstrip() + '\n' + ''.join(name + '.v\n' for name in mods) + '\n'
outputs = {'rocq/verify.sh':verify.encode(), 'rocq/_CoqProject':project.encode(), str(reviewcopy.relative_to(R)):review.read_bytes()}
regpins = {path:hashlib.sha256(value).hexdigest() for path,value in outputs.items() if path.startswith('rocq/')}
scope = (p['scope'] + ' All eight new targets passed independent kernel checking with exact reuse of 4,432 audited dependencies, giving a 4,440-module cumulative target-checked boundary. '
    'This is not a full recursive audit or a complete parallel driver theorem. The old Main.finish successful-flush erasure witness and noMark=true installation limitation remain explicit.')
historical = (p['historical_status_note'] + ' That pending status is historical: the independent kernel subsequently passed all eight final pairs. '
    'All twelve firstcheck attempts and the one approved busy-binder annotation remain recorded; attempt13 was not run. No proof statement or memory guard was weakened.')
cp = copy.deepcopy(prior)
cp.update(recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(), module_count=4440,
    new_modules=mods, changed_prior_modules=[], files={**{'rocq/'+name+'.v':objects[name]['source_sha256'] for name in mods}, **regpins},
    kernel_log=raw['kernel_log'], kernel_log_sha256=raw['kernel_log_sha256'],
    compile_logs={name:{'log':str(Path(row['log']).relative_to(R)), 'sha256':row['log_sha256']} for name,row in p['firstcheck_records'].items()},
    compile_seconds=round(sum(row['module_seconds'] for row in p['firstcheck_records'].values()),2),
    compile_peak_rss_kib=max(row['module_peak_rss_kib'] for row in p['firstcheck_records'].values()),
    kernel_seconds=raw['seconds'], peak_rss_kib=raw['peak_rss_kib'], kernel_minimum_system_memory_free_percentage=79,
    scope=scope, explicit_remaining_boundaries=p['explicit_remaining_boundaries'][1:], historical_source_status_correction=historical,
    previous_source_object_pairs_verified=4432, unaffected_prior_objects_preserved=4432,
    prior_identity_check={'checkpoint':p['prior_checkpoint'], 'checkpoint_sha256':sha(priorpath), 'saved_commit':'93337ca4ee0d2ebcbc012c6bc42ada7d7dc17d10'},
    compile_evidence_kind='Eight successful local source/object pairs from attempts1,3,4,6,12; all12 attempt records retained; independent target kernel audit passed.',
    successful_firstcheck_evidence=p['firstcheck_records'], native_audit_proposal=str(P.relative_to(R)), native_audit_proposal_sha256=sha(P),
    native_raw_receipt=str(rawpath.relative_to(R)), native_raw_receipt_sha256=sha(rawpath), kernel_command=raw['command'], native_guards=raw['guards'],
    kernel_checker_exited_and_reaped=True, kernel_helper_terminal_status_reported_by_root={'session':90658,'exit_code':0,'reaped':True,'separate_stdoutstderr_capture':False},
    objects=objects, controlled_local_build_evidence=dict(p['evidence_files']),
    transcription_files={**prior['transcription_files'], **{path:digest for path,digest in paths.items() if path.startswith('verification/')}},
    full_port_complete=False, fully_recursive_audited_module_count=3299, final_recursive_audit_required=True)
canonical = p['expected_checkpoint']; assert not (R / canonical).exists()
outputs[canonical] = encoded(cp)
new = copy.deepcopy(old)
frozen = {**{'rocq/'+name+'.v':pair['source_sha256'] for name,pair in objects.items()}, **regpins}; assert len(frozen) == 4442
for path, digest in old['latest_rocq_source_sha256'].items():
    if path not in regpins: assert frozen[path] == digest
new['latest_rocq_source_sha256'] = frozen
new['latest_source_sha256'].update({**paths, **frozen, canonical:hashlib.sha256(outputs[canonical]).hexdigest()})
key = 'rocq_parallel_worker_claim_machine'; assert key not in new['latest_checks']
new['latest_checks'][key] = dict(exit_code=0, log=raw['kernel_log'].removeprefix('verification/'), manifest=canonical.removeprefix('verification/'),
    scope=scope, historical_source_status_correction=historical,
    command='Independent native kernel check of 8 new targets; exactly 4432 accepted dependency pairs and 703 libraries reused; 4440 cumulative target boundary.')
new['current_checked_boundaries']['rocq_main'] = canonical.removeprefix('verification/'); new['recorded_utc'] = cp['recorded_utc']
rollback = copy.deepcopy(new)
for key0 in ['latest_rocq_source_sha256','latest_source_sha256','recorded_utc']: rollback[key0] = old[key0]
del rollback['latest_checks'][key]; rollback['current_checked_boundaries']['rocq_main'] = old['current_checked_boundaries']['rocq_main']
assert rollback == old
outputs['verification/RESULTS.json'] = encoded(new)
status = (R / 'verification/STATUS.md').read_text(); begin = status.index('Computed checking:'); end = status.index('\n\n', begin)
paragraph = 'Computed checking: ' + scope + ' Evidence: `' + canonical.removeprefix('verification/') + '`.'
outputs['verification/STATUS.md'] = (status[:begin] + paragraph + status[end:] +
    '\nWorker control, claim, cursor and count availability: all eight new targets passed the independent kernel in 21.99 seconds, with a peak of 3,097,392 KiB and minimum system free percentage of 79; all four unsafe-assumption categories were empty. '
    + historical + ' The original 600-second/12-GiB/20-percent/o=20 kernel guards and 300-second/12-GiB/20-percent/o=1 compiler guards are unchanged.\n').encode()
expected = {**paths, **{path:hashlib.sha256(value).hexdigest() for path,value in outputs.items()}}
report = dict(status='applied_Main4440_host_record_no_Git' if a.apply else 'validated_Main4440_host_record_no_shared_writes',
    required_head='7b3836f51b2f9685f86f1c4802301822af1da563', exact_stage_sha256=expected, exact_stage_paths=sorted(expected),
    checkpoint=canonical, checkpoint_sha256=hashlib.sha256(outputs[canonical]).hexdigest(), source_object_pairs=4440,
    library_objects=703, independent_kernel_receipt_sha256=sha(rawpath), preserved_HOL_cache_and_X645556=True,
    separate_stdoutstderr_capture=False, no_compiler_checker_process_or_Git_action=True,
    full_port_complete=False, final_recursive_audit_required=True)
if a.apply:
    for path, value in outputs.items(): (R / path).write_bytes(value)
    for path, digest in expected.items(): pin(R / path, digest)
a.output.write_text(json.dumps(report, indent=2) + '\n')
print(report['status'], 'exact_paths', len(expected), 'pairs', len(objects), 'checkpoint_sha256', report['checkpoint_sha256'])
