"""Root metadata disposition; does not reopen or decode archive payloads."""
import datetime
import hashlib
import json
from pathlib import Path

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
E = C / 'evidence'

def read(path, expected=None):
    raw = Path(path).read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    if expected is not None and sha != expected:
        raise ValueError('changed metadata: ' + str(path))
    return json.loads(raw), {'path': str(path), 'sha256': sha}

def issue(peer_path, peer_sha, session, output_name):
    peer, peer_ref = read(peer_path, peer_sha)
    root, _ = read(C/'persistent-string-promotion-generation4-preservation-root-actual-review-v1.json',
                   'a70c1c8b32dacf0069d7a5abbd6165abc767d49ec8b6eae1caef803f63b02ded')
    manifest, manifest_ref = read(E/'persistent-string-promotion-failure-v4/archive-manifest.json',
                                  '3565a313c966290fb2274003f33e1fafd3edd234743d8702bbabbf1881135608')
    assert peer['schema'] == 'persistent_string_promotion_later_failure_preservation_review_v7'
    assert peer['reviewer'] == 'v8_binder_resume' and peer['blocking_findings'] == []
    assert peer['whole_generation_manifest'] == manifest_ref
    assert peer['whole_generation_preserved'] is peer['originals_unchanged'] is True
    assert root['whole_failed_generation_preserved'] is root['originals_unchanged_during_preservation'] is True
    for record in (root, peer, manifest):
        assert record['proof_acceptance'] is record['full_port_complete'] is False
    assert peer['usable_as_origin'] is manifest['usable_as_origin'] is False
    failed, _ = read(**{'path': peer['failed_collection']['path'], 'expected': peer['failed_collection']['sha256']})
    assert failed['session_id'] == session and failed['tool_result']['exit_code'] == 1
    success_path = E/'persistent-string-promotion-generation4-preservation-actual-v2/tool-terminal-collection.json'
    success, success_ref = read(success_path, 'e508c672af240cdea6ee615ca2a1805f6c177f6df527d7249aaa7455f4099946')
    assert success['session_id'] == 46479 and success['tool_result']['exit_code'] == 0
    assert peer['preservation_collections'] == [success_ref]
    for key in ('failed_collection', 'whole_generation_manifest'):
        value = peer[key]
        assert peer['checked_files'][value['path']] == value['sha256']
    assert peer['checked_files'][success_ref['path']] == success_ref['sha256']
    archive = manifest['archive']
    assert archive['sha256'] == '8d273cca4b401d34896fe8e0f641aaafc0d9d306640fa98aea4847741e43e499'
    assert peer['checked_files'][archive['path']] == archive['sha256']
    assert str(R/'rocq/AguaLArenaPoolCopy0Loop.v') not in peer['checked_files']
    # These are finite metadata/source pins. The archive was already rehashed
    # by root a70c; it is intentionally not read by this disposition helper.
    for path, sha in peer['checked_files'].items():
        if path == archive['path']:
            continue
        assert hashlib.sha256(Path(path).read_bytes()).hexdigest() == sha, path
    now = datetime.datetime.now(datetime.timezone.utc).isoformat()
    assert peer['recorded_utc'] <= now
    record = dict(schema='persistent_string_promotion_later_failure_preservation_v7',
                  issuer='root', recorded_utc=now, failed_session=session,
                  failed_collection=peer['failed_collection'], whole_generation_manifest=manifest_ref,
                  whole_generation_preserved=True, originals_unchanged=True, usable_as_origin=False,
                  preserved_by_sessions=[46479], independent_review=peer_ref,
                  proof_acceptance=False, full_port_complete=False)
    path = C/output_name
    with path.open('x') as stream:
        json.dump(record, stream, indent=2, sort_keys=True); stream.write('\n')
    return {'path': str(path), 'sha256': hashlib.sha256(path.read_bytes()).hexdigest()}

if __name__ == '__main__':
    result = issue(C/'persistent-string-promotion-generation4-preservation-independent-actual-review-v1.json',
                  'dcc2ff56604d1834172b86156b4449525a0e65f1e997bf51a174b68591fcaf7b', 35992,
                  'persistent-string-promotion-generation4-failure-preservation-root-disposition-v1.json')
    print(json.dumps({'disposition': result, 'proof_acceptance': False, 'full_port_complete': False}, sort_keys=True))
