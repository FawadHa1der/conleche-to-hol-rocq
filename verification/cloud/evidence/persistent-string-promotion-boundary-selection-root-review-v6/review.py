"""Root finite metadata review, excluding payloads and oversized original report."""
import datetime
import hashlib
import json
from pathlib import Path
import stat
import sys

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
E = C / 'evidence'
P = 'persistent-string-promotion-'
H = E / (P + 'boundary-selection-v7-draft')
D = E / (P + 'boundary-selection-v7-bounded-projection')
PEER = C / (P + 'boundary-selection-independent-review-v7.json')
OUT = C / (P + 'boundary-selection-root-draft-review-v6.json')
OVERSIZE = H / 'finite-metadata-closure.json'
checked = {}

def encode(value):
    return (json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + '\n').encode()

def read(path, expected=None):
    path = Path(path)
    assert path != OVERSIZE
    assert path.is_relative_to(C) or (path.is_relative_to('/workspace/.proof-native') and path.suffix == '.json')
    assert path.suffix in ('.py', '.json', '.md', '.txt')
    before = path.lstat()
    assert stat.S_ISREG(before.st_mode) and before.st_nlink == 1
    assert path.resolve(strict=True) == path and before.st_size <= 16 * 2**20
    raw = path.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    assert expected is None or digest == expected, str(path)
    after = path.lstat()
    assert all(getattr(before, k) == getattr(after, k) for k in ('st_dev', 'st_ino', 'st_size', 'st_mtime_ns', 'st_ctime_ns', 'st_mode', 'st_nlink'))
    checked[str(path)] = digest
    return raw

def doc(path, expected=None):
    return json.loads(read(path, expected))

def ref(path):
    return {'path': str(path), 'sha256': checked[str(path)]}

def main():
    assert len(sys.argv) == 2 and len(sys.argv[1]) == 64
    peer = doc(PEER, sys.argv[1])
    assert peer['schema'] == 'persistent_string_promotion_boundary_selection_independent_review_v7'
    assert peer['reviewer'] != 'root' and peer['metadata_review_passed'] is True and peer['blocking_findings'] == []
    assert all(peer[k] is False for k in ('actual_prepare_executed', 'payload_hashes_or_current_absence_verified', 'proof_acceptance', 'full_port_complete'))
    for p, h in peer['checked_files'].items():
        read(p, h)
    binding = doc(H / 'boundary-bindings.draft.json', 'e1a168fdf3ebc5b3cbcef2b9cf6103eeeca3cee4e3ada103fb4262d92fb0f683')
    assert len(binding) == 17 and len(binding['input_refs']) == 7570
    baseline = doc(E / (P + 'boundary-selection-v6/boundary-bindings.draft.json'), '6dda92aceb32de000ba451828f85c5744c78afa5d6139f29a8d7d01ac59617ad')
    old_loop = '5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f'
    old_pool = '31b28fa5d3ce18ed663188c376c601727b74afc568075b0997d8c0092a0dc280'
    redirects = {
        (str(R / 'rocq/AguaLArenaPoolCopy0Loop.v'), old_loop): str(E / 'pool-copy0-loop-conversion-repair-source-v1/before/AguaLArenaPoolCopy0Loop.v'),
        (str(R / 'rocq/AguaLArenaPoolCopy0.v'), old_pool): str(E / 'pool-copy0-body-reduction-repair-source-v1/before/AguaLArenaPoolCopy0.v'),
    }
    for p, h in baseline['input_refs'].items():
        assert binding['input_refs'].get(redirects.get((p, h), p)) == h
    assert all(binding[k] == baseline[k] for k in baseline if k not in ('recorded_utc', 'input_refs', 'post_disposition_jobs', 'all_known_control_pids'))
    assert binding['input_refs'][str(R / 'rocq/AguaLArenaPoolCopy0.v')] == '51671305ba1c9b5ea92a060a8461e0be228f1f1f839b5f25d3ea70dd1f6a564d'
    assert binding['input_refs'][str(R / 'rocq/AguaLArenaPoolCopy0Loop.v')] == '9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6'
    history = doc(E / (P + 'post-history-root-v11/post-disposition-history.json'), '4e6cd61db5f20523650cd5b5767f45b440bc6f483e7b397689e970b65678821f')
    assert binding['post_disposition_jobs'] == history['jobs'] and len(history['jobs']) == 7
    assert history['jobs'][:5] == baseline['post_disposition_jobs']
    assert [j['session_id'] for j in history['jobs']] == [72360, 87689, 35992, None, 46479, 73700, 64642]
    assert binding['all_known_control_pids'] == history['all_known_control_pids'] and len(binding['all_known_control_pids']) == 42
    selected = doc(H / 'history-selection.json', '5accba5115bb6312887c6cb6abee330909a296904d0561561f63b3c2f24abf8a')
    assert selected['jobs'] == history['jobs'] and selected['leader_count'] == len(selected['leaders']) == 467
    assert selected['control_pids'] == binding['all_known_control_pids']
    assert selected['new_command_receipt_metadata_hashed'] == 116 and selected['null_session_retained'] is True
    manifest = doc(H / 'manifest.json', '0ba976ba4c6715b784a10bedc901ca42831dce34c6d59f1cb3f57fa6b89a0917')
    for p, h in manifest['checked_files'].items():
        if p != str(OVERSIZE):
            read(p, h)
    assert len(manifest['actual_metadata_inputs']) == 672
    for p, h in manifest['actual_metadata_inputs'].items():
        read(p, h)
    projection_manifest = doc(D / 'manifest.json', '1efc26c7316a7ad0799a015b57d1a2ef498f4711bb8dbb425f79a06dc120d492')
    for p, h in projection_manifest['checked_files'].items():
        read(p, h)
    doc(D / 'projection-freeze.json', 'e530e9bf127703e932de8835ae69b58a203435f9f9da5d081bcdf836e4c768b9')
    index = doc(D / 'bounded-closure.json', 'b07e8f84150a9269c0dae836513d9e32fbc5123ccb52df31a53bfd3f2d131e89')
    assert index['pins'] == binding['input_refs'] and len(index['origin_parts']) == 15
    origins = {}
    for part in index['origin_parts']:
        rows = doc(part['path'], part['sha256'])['origins']
        assert not (set(rows) & set(origins))
        origins.update(rows)
    assert set(origins) == set(binding['input_refs'])
    original = {k: index[k] for k in ('pins', 'historical_pair_redirects', 'historical_lexical_alias_declarations', 'opaque_archive_inventories', 'proof_acceptance', 'full_port_complete')}
    original['origins'] = origins
    reconstructed = encode(original)
    expected = 'b3c19514932727a5ebf8c3ffd72d1a66a9877b74b4787a56ffb8c790028988ab'
    assert len(reconstructed) == 18841250 and hashlib.sha256(reconstructed).hexdigest() == expected
    assert manifest['checked_files'][str(OVERSIZE)] == expected and str(OVERSIZE) not in checked
    census = doc(H / 'leaf-size-metadata-final.json', '20a25daef3056ebffb5a06f36ec9a727238ebe315efd06666a73128af8e858b6')
    assert set(census['leaves']) == set(binding['input_refs'])
    assert sum(row['size'] for row in census['leaves'].values()) == census['total_stat_bytes'] == 1638318523
    assert all(row['nlink'] == 1 and stat.S_ISREG(row['mode']) and 0 <= row['size'] <= 256 * 2**20 for row in census['leaves'].values())
    assert census['caps'] == {'files': 8192, 'leaf_bytes': 256 * 2**20, 'metadata_read_bytes': 16 * 2**20, 'total_bytes': 2 * 2**30}
    config = doc(H / 'source-anchors.pending.json', '8cd0313bf0173d2d27bc95fe6448d4e300d2b24389b468ca0f95edde291f30b9')
    for name in ('source_root', 'source_peer', 'materializer_root', 'materializer_peer'):
        r = config['successor_anchors'][name]
        review = doc(r['path'], r['sha256'])
        assert review['source_review_passed'] is True and review['blocking_findings'] == []
        assert datetime.datetime.fromisoformat(review['recorded_utc']) <= datetime.datetime.fromisoformat(binding['recorded_utc'])
    read(Path(__file__).resolve())
    result = {
        'schema': 'persistent_string_promotion_boundary_selection_root_draft_review_v6',
        'issuer': 'root', 'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'status': 'finite_metadata_selection_reviewed_pending_quiescent_physical_capture',
        'binding': ref(H / 'boundary-bindings.draft.json'), 'independent_review': ref(PEER),
        'checked_files': dict(sorted(checked.items())), 'input_count': 7570,
        'total_input_bytes_stat_only': 1638318523, 'post_disposition_command_jobs': 7,
        'declared_worker_groups': 467, 'declared_control_pids': 42,
        'all_4406_prior_pins_preserved_under_exact_historical_projection': True,
        'first_five_ordinary_jobs_unchanged': True, 'bounded_projection': ref(D / 'bounded-closure.json'),
        'original_report_digest_reconstructed_in_memory': expected,
        'oversized_original_current_bytes_rehashed': False,
        'actual_complete_closure_verified': False, 'actual_full_preparation_accepted': False,
        'all_original_payloads_reread': False, 'all_writers_must_be_quiescent_during_physical_capture': True,
        'gate_issued': False, 'compiler_launch_authorized': False,
        'proof_acceptance': False, 'full_port_complete': False,
    }
    raw = encode(result)
    OUT.open('xb').write(raw)
    print(json.dumps({'review': str(OUT), 'sha256': hashlib.sha256(raw).hexdigest(), 'checked_files': len(checked), 'input_count': 7570, 'full_port_complete': False}))

if __name__ == '__main__':
    main()
