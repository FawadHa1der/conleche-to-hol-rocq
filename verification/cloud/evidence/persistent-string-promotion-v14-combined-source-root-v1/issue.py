"""Root source-review issuance only; no operational imports or payload reads."""
import ast
import datetime
import hashlib
import json
import os
import stat
from pathlib import Path

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
E = C / 'evidence'
O = E / 'persistent-string-promotion-v14-combined-peer-held-v1'
D = E / 'persistent-string-promotion-v14-combined-source-root-v1'
PEER = C / 'persistent-string-promotion-recovery-independent-source-review-v14.json'
ROOT = C / 'persistent-string-promotion-recovery-root-source-review-v14.json'
LIMIT = 16 * 2**20
observed = {}
buffers = {}
checks = []

def need(value, label):
    if not value:
        raise ValueError(label)
    checks.append(label)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def encode(value):
    return (json.dumps(value, ensure_ascii=True, sort_keys=True,
                       separators=(',', ':'), allow_nan=False) + '\n').encode()

def pairs(rows):
    result = {}
    for key, value in rows:
        need(key not in result, 'unique JSON key')
        result[key] = value
    return result

def parse(raw):
    return json.loads(raw, object_pairs_hook=pairs,
                      parse_constant=lambda value: (_ for _ in ()).throw(ValueError(value)))

def identity(s):
    return (s.st_dev, s.st_ino, s.st_mode, s.st_nlink, s.st_size,
            s.st_mtime_ns, s.st_ctime_ns)

def read(path, expected=None):
    p = Path(path)
    need(p.is_absolute() and str(p) == str(path) and '..' not in p.parts
         and p.is_relative_to(R), 'finite repository metadata path')
    need(p.suffix in {'.py', '.json', '.md', '.txt'}, 'source metadata type')
    for parent in [p, *p.parents]:
        need(not stat.S_ISLNK(parent.lstat().st_mode), 'no symlink component')
    before = p.lstat()
    need(stat.S_ISREG(before.st_mode) and before.st_nlink == 1
         and 0 <= before.st_size <= LIMIT, 'bounded regular metadata leaf')
    fd = os.open(p, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        need(identity(os.fstat(fd)) == identity(before), 'open identity')
        with os.fdopen(fd, 'rb', closefd=False) as f:
            raw = f.read(LIMIT + 1)
        need(identity(os.fstat(fd)) == identity(before), 'read identity')
    finally:
        os.close(fd)
    need(identity(p.lstat()) == identity(before) and len(raw) == before.st_size,
         'post-read identity and size')
    raw.decode('utf-8')
    need(b'\0' not in raw, 'UTF8 text without NUL')
    h = sha(raw)
    need(expected is None or h == expected, 'exact pinned source metadata digest')
    item = {'sha256': h, 'bytes': len(raw)}
    need(str(p) not in observed or observed[str(p)] == item, 'stable repeated pin')
    observed[str(p)] = item
    buffers[str(p)] = raw
    need(sum(v['bytes'] for v in observed.values()) <= 64 * 2**20,
         'finite metadata aggregate')
    return raw

def doc(path, expected=None):
    return parse(read(path, expected))

def descriptor(path):
    return {'path': str(path), 'sha256': observed[str(path)]['sha256']}

def literal(raw, name):
    nodes = [n for n in ast.parse(raw).body if isinstance(n, ast.Assign)
             and len(n.targets) == 1 and isinstance(n.targets[0], ast.Name)
             and n.targets[0].id == name]
    need(len(nodes) == 1, 'single literal assignment ' + name)
    return ast.literal_eval(nodes[0].value)

def write(path, raw):
    with path.open('xb') as f:
        f.write(raw)
        f.flush()
        os.fsync(f.fileno())
    need(path.read_bytes() == raw, 'written bytes read back')
    return {'path': str(path), 'sha256': sha(raw), 'bytes': len(raw)}

def main():
    need(not PEER.exists() and not ROOT.exists() and not (D/'generation.json').exists(),
         'fresh root-only output destinations')
    manifest = doc(O/'manifest.json', '9b7b5e9bc4fc41fd665187d6bea4f468797d516cc4f43d5daf0c189512e9ce03')
    freeze = doc(O/'freeze.json', 'b092f213c4aa89747612f0063c1d3084d89e6f80189f8164c0908b941e541f02')
    need(freeze['manifest']['sha256'] == descriptor(O/'manifest.json')['sha256'], 'held freeze manifest')
    for field in ('own_analysis_files', 'independent_finite_packet'):
        for p, v in manifest[field].items():
            need(len(read(p, v['sha256'])) == v['bytes'], 'held manifest byte count')
    peer_raw = read(O/'combined-peer.held.json', '84dd7a0aa52e34116c5b3ada20ca52965c02149d2119d04c96521a8dd1086010')
    peer = parse(peer_raw)
    need(len(peer_raw) == 138114 and encode(peer) == peer_raw, 'exact compact peer encoding')
    need(set(peer) == set('schema reviewer recorded_utc source_review_passed blocking_findings checked_files scope offline_source_review_provenance execution_authorization runtime_admission proof_acceptance full_port_complete'.split()), 'peer twelve fields')
    need(peer['schema'] == 'persistent_string_promotion_recovery_independent_source_review_v13'
         and peer['source_review_passed'] is True and peer['blocking_findings'] == [], 'peer source review passes')
    need(all(peer[k] is False for k in ('execution_authorization', 'runtime_admission', 'proof_acceptance', 'full_port_complete')), 'peer no execution/proof authority')
    provenance = peer['offline_source_review_provenance']
    need(len(provenance) == 16 and provenance == doc(O/'provenance.json'), 'offline sixteen descriptors')
    source_docs = {}
    for role, ref in provenance.items():
        raw = read(ref['path'], ref['sha256'])
        if ref['path'].endswith('.json'):
            source_docs[role] = parse(raw)
    independent = doc(O/'independent-v1/review.json', 'd601c21b5238d668910afe43a1a530e64a6891e371cf4232852f724ab635902f')
    need(independent['source_review_passed'] is True and independent['blocking_findings'] == []
         and independent['check_count'] == 123, 'independent finite review passed')
    for p, v in independent['checked_source_metadata'].items():
        need(len(read(p, v['sha256'])) == v['bytes'], 'independent metadata pin')
    inventory = source_docs['bounded_source_hash_inventory']
    known = peer['checked_files']
    need(len(known) == 900 and known == {p: v['sha256'] for p, v in inventory['checked_files'].items()}, 'exact observed source900 map')
    need(inventory['checked_file_bytes'] == 31172420 and inventory['checked_file_count'] == 900
         and inventory['current_module_source_count'] == 694
         and inventory['current_module_source_bytes_authenticated'] is True, 'actual bounded source inventory scope')
    actual = doc(O/'source-review-tool-return.json', '3e2dce9ab86a31b31bb47ba3fe102f82415f20fbcf941dd6230c3557195c4770')
    need(actual['chunk_id'] == '966888' and actual['exit_code'] == 0, 'actual source observation terminal')
    actual_output = parse(actual['output'])
    need(actual_output['source_inventory'] == provenance['bounded_source_hash_inventory']
         and actual_output['held_peer']['sha256'] == sha(peer_raw)
         and actual_output['source_bytes'] == 31172420, 'actual source observation joins')
    component = source_docs['component_recipe']
    need(known == component['component_resolved_content_pin_predictions'], 'component exact900')
    audit = source_docs['conditional_map_audit']
    need(audit['audit_passed'] is True and audit['blocking_findings'] == []
         and audit['conditional_combined_map_count'] == 901
         and audit['additional_pairs_required_in_new_combined_map_by_audited_readers'] == {}, 'conserved-reader sufficiency audit')
    need(audit['old_root_extras']['count'] == 378 and audit['old_root_extras']['all_retained_in_old_SC'] is True, 'all historical extras retained separately')
    concrete = source_docs['canonical_source_review']
    generation = source_docs['canonical_source_generation']
    need(concrete['source_placement_review_passed'] is True and concrete['blocking_findings'] == [], 'four-source placement peer passed')
    need({p: v['sha256'] for p,v in generation['actual_outputs'].items()} == concrete['checked_files'], 'actual generation four-pin join')
    roles = concrete['actual_source_outputs_read']
    for role, ref in roles.items():
        need(known.get(ref['path']) == ref['sha256'], 'concrete role in900 ' + role)
        need(len(read(ref['path'], ref['sha256'])) == ref['bytes'], 'concrete role byte count')
    plan = parse(buffers[roles['plan']['path']])
    old_plan = doc(C/'persistent-string-promotion-launcher-candidate-v13.json', '0b5b53e90042105894db501fe680c4f648dcb22995915644aafa3b655182e498')
    need(len(plan['source_inputs']) == 893 and len(old_plan['source_inputs']) == 892
         and all(plan['source_inputs'].get(p) == h for p,h in old_plan['source_inputs'].items()), 'all892 prior explicit inputs conserved')
    mat_path = E/'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py'
    mat = read(mat_path, '5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71')
    sources = literal(mat, 'SOURCES')
    helpers = literal(buffers[roles['guard']['path']], 'HELPERS')
    required = dict(plan['source_inputs'])
    for role in ('plan', 'guard', 'outer'):
        required[roles[role]['path']] = roles[role]['sha256']
    for role in ('prepared_context', 'prepared_context_root', 'prepared_context_peer'):
        p,h = sources[role]
        required[p] = h
    required.update({str(C/(name+'.py')):h for name,h in helpers.items()})
    need(required == known, 'exact conserved MAT source_closure900 excluding peer')
    for role in ('repair_source_candidate','repair_source_manifest','repair_source_freeze','repair_independent_review','repair_root_review'):
        need(provenance[role]['path'] not in known, 'repair provenance remains offline ' + role)
    need(str(PEER) not in known and str(ROOT) not in known, 'no root or peer self-hash cycle')
    now = datetime.datetime.now(datetime.UTC).isoformat(timespec='microseconds')
    need(len(now) == 32 and datetime.datetime.fromisoformat(peer['recorded_utc']) <= datetime.datetime.fromisoformat(now), 'actual root UTC after peer review')
    peer_ref = {'path': str(PEER), 'sha256': sha(peer_raw)}
    root = {'schema':'persistent_string_promotion_recovery_root_source_review_v13',
            'issuer':'root', 'recorded_utc':now, 'source_review_passed':True,
            'blocking_findings':[], 'checked_files':{**known, str(PEER):sha(peer_raw)},
            'independent_source_review':peer_ref, 'execution_authorization':False,
            'proof_acceptance':False, 'full_port_complete':False}
    root_raw = encode(root)
    need(len(root) == 10 and len(root['checked_files']) == 901 and len(root_raw) == 133101, 'closed10 compact root901 actual byte count')
    peer_output = write(PEER, peer_raw)
    root_output = write(ROOT, root_raw)
    result = {'schema':'promotion_v14_combined_source_root_issuance_v1',
              'recorded_utc':now, 'source_review_passed':True, 'blocking_findings':[],
              'canonical_peer':peer_output, 'canonical_root':root_output,
              'held_peer':descriptor(O/'combined-peer.held.json'),
              'independent_held_review':descriptor(O/'independent-v1/review.json'),
              'bounded_source_inventory':provenance['bounded_source_hash_inventory'],
              'source900_scan_repeated':False, 'checked_source_metadata':observed,
              'source_metadata_file_count':len(observed),
              'source_metadata_bytes':sum(v['bytes'] for v in observed.values()),
              'review_check_count':len(checks), 'old892_inputs_retained':True,
              'old15721_selection_must_remain':True, 'offline_provenance_in_runtime_map':False,
              'operational_source_imported_or_executed':False, 'MAT9_placed':False,
              'runtime_admission':False, 'current_SC_capture_or_absence_claim':False,
              'final_U_K_R_fit_established':False, 'proof_acceptance':False,
              'full_port_complete':False}
    report = write(D/'generation.json', encode(result))
    print(json.dumps({'generation':report, 'canonical_peer':peer_output,
                      'canonical_root':root_output, 'metadata_files':len(observed),
                      'metadata_bytes':result['source_metadata_bytes'],
                      'runtime_admission':False, 'proof_acceptance':False,
                      'full_port_complete':False}, sort_keys=True))

if __name__ == '__main__':
    main()
