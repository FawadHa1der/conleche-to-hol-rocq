"""Bounded read-only Table21 endpoint review; no compiler, proof, queue or signal."""
from pathlib import Path
import argparse, hashlib, json, subprocess, tempfile

R = Path(__file__).resolve().parents[3]
L = R / 'port/verification/logs'

def sha(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as f:
        for b in iter(lambda: f.read(1048576), b''):
            h.update(b)
    return h.hexdigest()

ap = argparse.ArgumentParser()
ap.add_argument('--output')
args = ap.parse_args()
P = L / 'hol-native-table21-warm-proposal-v1.json'
C = L / 'hol-native-table21-warm-attempt1-checkpoint.json'
assert sha(P) == '21972bb22e3c33580c5f3716847e1003c582ed019f8b7b2fd5294acc42506125'
assert sha(C) == 'd15f8fcc246707dbfce20e314968913469e9fa4dc2ff58cabf0c2ea88fe64243'
p = json.loads(P.read_text())
c = json.loads(C.read_text())
assert c['proposal_sha256'] == sha(P)
assert c['status'] == 'native_table21_warm_ready_pending_independent_review'
assert c['new_parent_retained'] and c['child_actual_exit_verified']
assert c['guard_stop'] is None and c['exception'] is None and c['cleanup'] == []
assert c['closed_exports'] == 122 and c['source_axioms'] == 3
assert c['new_baseline_units'] == p['expected_baseline_units']
assert len(c['new_baseline_units']) == 223
assert c['limits'] == p['limits']
assert c['old_parent_never_signalled'] and c['linux_parents_untouched']

# Reuse the frozen static reviewer, which rehashes all original sources/objects,
# checks the original receipt branches, initializes quotation/open dependencies,
# checks every CMO/CMI CRC and all three control compiler exits/reaps, and checks
# the five older native parents. This invokes metadata tools only.
static_path = L / 'hol-native-table21-warm-static-review-v1.py'
assert sha(static_path) == '2c0e1f6809068c7d8728034bb17a7b4b4e5236cfba5b3797f7b4be6263c87570'
r = subprocess.run([p['python'], str(static_path)], check=True, capture_output=True,
                   text=True, timeout=120)
static = json.loads(r.stdout)
assert static['pins'] == 1772 and static['original_artifacts'] == 63
assert static['objects'] == 24 and static['expected_exports'] == 122
assert static['prospective_baseline_units'] == 223
assert static['direct_hypotheses_and_frees_audit']

# Verify the exact new/old process identities and the authenticated target exit,
# including the raw export marker order, old READY boundary and baseline.
idle_path = L / 'hol-native-table21-idle-v1.py'
assert sha(idle_path) == 'f9069b0d8badedb79ffae9a8f1af8917b229fac81ac28a41ed48c80bb15607a1'
r = subprocess.run([p['python'], str(idle_path), '--checkpoint', str(C),
                    '--checkpoint-sha256', sha(C)], check=True, capture_output=True,
                   text=True, timeout=60)
idle = json.loads(r.stdout)
assert idle['new_parent'] == c['new_parent_identity']
assert idle['new_parent']['pid'] == 87910 and idle['baseline_units'] == 223

archive = json.loads((L / 'hol-native-table21-raw-archive-v1.json').read_text())
for x in archive['copies']:
    assert sha(x['archived']) == x['sha256']
    # Session logs may grow only through a future separately reviewed request;
    # their original prefix is immutable and authenticated by the idle reader.
    if x['source'] != c['new_session_log']:
        assert sha(x['source']) == x['sha256']
    else:
        raw = Path(x['source']).read_bytes()
        assert hashlib.sha256(raw[:c['new_session_log_bytes']]).hexdigest() == x['sha256']
assert sha(L / 'hol-native-table21-export-ledger-v1.json') == c['export_ledger_sha256']

# Decode the archived structural conclusions independently, preserving exact
# typed-binder identity. The eleven pure regression cases include malformed
# input and shadowing; none invokes the kernel or derives a theorem.
free_path = L / 'hol-native-table21-export-free-variable-review-v1.py'
assert sha(free_path) == '05b9857efb3f1a4bcb77114e532ec0031a37fbfc3a568f29fc896c7e8c474e5e'
with tempfile.TemporaryDirectory(prefix='table21-raw-free-review-') as tmp:
    result_path = Path(tmp) / 'review.json'
    subprocess.run([p['python'], str(free_path), '--output', str(result_path)],
                   check=True, capture_output=True, text=True, timeout=30)
    free_review = json.loads(result_path.read_text())
    original = L / 'hol-native-table21-export-free-variable-review-v1.json'
    assert sha(original) == '6076357c2835bf2e586de8f26641821fcdc6bdf978419410eeff3d75dcad7ceb'
    assert free_review == json.loads(original.read_text())
assert free_review['export_count'] == 122 and free_review['nonclosed_exports'] == []
assert free_review['pure_decoder_regression_cases'] == 11

request = Path(p['request_directory']) / 'request.txt'
expected_request = ('\t'.join(p['load_objects']) + '\n').encode()
assert request.read_bytes() == expected_request and len(expected_request) == 3428
assert sha(request) == c['request_sha256'] == p['request_sha256']
write = c['request_write_state']
assert c['request_frame_complete'] and write['offset'] == c['request_bytes'] == 3428
assert write['events'] == []
position = 0
for x in write['calls']:
    assert x['offset'] == position and 0 < x['count'] <= x['requested'] <= c['pipe_buf']
    position += x['count']
assert position == 3428
assert c['acknowledged_identity'] == c['child_identity']

initial = c['initial_host_sample']
assert initial['actual_free_kib'] >= p['limits']['prelaunch_free_kib'] == 6291456
assert initial['pressure_free_percent'] >= 20
samples = c['samples']
assert samples and all(x['seconds'] <= c['elapsed_seconds'] for x in samples)
assert all(a['seconds'] <= b['seconds'] for a, b in zip(samples, samples[1:]))
peak = max(x['new_groups_rss_kib'] for x in samples)
minimum_free = min([initial['actual_free_kib']] + [x['host']['actual_free_kib'] for x in samples])
minimum_pressure = min([initial['pressure_free_percent']] + [x['host']['pressure_free_percent'] for x in samples])
assert peak == c['peak_new_groups_rss_kib'] == 45840
assert minimum_free == c['minimum_actual_free_kib'] == 6665808
assert minimum_pressure == c['minimum_pressure_free_percent'] == 76
assert peak <= p['limits']['group_rss_kib'] == 1048576
assert minimum_free >= p['limits']['host_free_kib'] == 2097152
assert minimum_pressure >= p['limits']['host_free_percent'] == 20
assert c['elapsed_seconds'] < p['limits']['seconds'] == 180

result = {
    'status': 'native_table21_endpoint_read_only_recheck_passed',
    'proposal_sha256': sha(P), 'checkpoint_sha256': sha(C),
    'reviewer_sha256': sha(__file__), 'exact_pins': 1772,
    'original_proof_units': 21, 'original_artifact_count': 63,
    'loaded_objects': 24, 'ordered_closed_exports': 122,
    'baseline_units': 223, 'source_axioms': 3,
    'self_and_import_crc_comparisons': static['self_import_crc_comparisons'],
    'static_review': static, 'idle': idle,
    'raw_free_variable_review': free_review,
    'complete_write_ledger': write,
    'elapsed_seconds': c['elapsed_seconds'], 'initial_host_sample': initial,
    'peak_group_rss_kib': peak, 'minimum_actual_free_kib': minimum_free,
    'minimum_pressure_free_percent': minimum_pressure,
    'active_uninitialized_controller_units': p['new_parent_uninitialized_globals_for_future_admission'],
    'retention': 'All six native and 48 Linux parents retained; no parent termination or mutation.',
    'limitations': 'Only sealed Source_table_type_laws and its exact21-module dependency slice restored. Fresh available-history entry/table targets remain uncompiled/unsealed. Accepted-pass graph law, actual GraphRecKit and declaration fold remain open. New structural conclusions are not compared to historical encoded conclusions. Interface constraints do not admit uninitialized implementations.',
    'read_only': True,
}
s = json.dumps(result, indent=2) + '\n'
if args.output:
    out = Path(args.output)
    assert not out.exists()
    out.write_text(s)
print(s, end='')
