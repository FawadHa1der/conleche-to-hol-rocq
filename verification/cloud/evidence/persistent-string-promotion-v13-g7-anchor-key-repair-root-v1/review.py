"""Review the exact held anchor-key repair; do not execute or promote it."""
import ast, datetime, hashlib, json, os
from pathlib import Path
R = Path('/workspace/conleche-to-hol-rocq'); C = R / 'verification/cloud'; E = C / 'evidence'
D = E / 'persistent-string-promotion-v13-g7-anchor-key-repair-source-v1'
checked = {}
def read(p, h):
    p = Path(p); assert p.is_relative_to(R) and p.resolve(strict=True) == p and p.is_file() and not p.is_symlink()
    raw = p.read_bytes(); assert len(raw) <= 16 * 2**20 and hashlib.sha256(raw).hexdigest() == h, str(p)
    assert str(p) not in checked or checked[str(p)] == h
    checked[str(p)] = h
    return raw
def doc(p, h): return json.loads(read(p, h))
manifest = doc(D / 'source-manifest.json', 'a97111bc8821f427470de9ea5d15200f82cad7bce4e76b5771c6a1f2435af9ea')
freeze = doc(D / 'freeze.json', '00835e3ba3a5390e5f70790c322d06e197bc9bd000dd35dcc36b7ec3c582697e')
peer = doc(D / 'independent-v1/final-review.json', 'e734e2940f527868b561deec0ca7973b4f1e2a0091092e9e7d102d8cc3c75a9f')
for mapping in [manifest['checked_files'], peer['checked_files']]:
    for p, h in mapping.items():
        read(p, h)
assert peer['candidate_source_review_passed'] is True and peer['blocking_findings'] == []
assert peer['entire_candidate_bytes_match_independent_prediction'] is True
assert peer['candidate'] == manifest['candidate'] == freeze['candidate']
for obj in [manifest, freeze, peer]:
    assert obj['execution_authorization'] is obj['proof_acceptance'] is obj['full_port_complete'] is False
old = read(manifest['source']['path'], manifest['source']['sha256'])
new = read(manifest['candidate']['path'], manifest['candidate']['sha256'])
bad = b"V13_G7_ANCHORS['source_root']"; good = b"V13_G7_ANCHORS['root_source']"
assert old.count(bad) == 1 and old.replace(bad, good) == new and len(old) == len(new) == 208248
tree = ast.parse(new)
anchors = next(ast.literal_eval(n.value) for n in tree.body if isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'V13_G7_ANCHORS' for t in n.targets))
assert 'source_root' not in anchors and anchors['root_source'] == {'path': str(C / 'persistent-string-promotion-generation7-preservation-root-source-review-v1.json'), 'sha256': '29d1eac89f426781d0d6c8f393865c339e80664394f4814a61cb0d1f722ca9ac'}
assert old.count(b'archive87576.source_root_checked') == new.count(b'archive87576.source_root_checked') == 1
reg = doc(manifest['author_regression']['path'], manifest['author_regression']['sha256'])
assert reg['check_count'] == 355 and reg['rejection_count'] == 43 and reg['full_preparation_validated'] is reg['provider_executed'] is False
assert [x['entry_count'] for x in reg['complete_map_stub_handoffs']] == [3214, 214]
record = {'schema': 'promotion_v13_g7_anchor_key_repair_root_source_review_v1', 'issuer': 'root', 'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(), 'source_review_passed': True, 'blocking_findings': [],
 'source': manifest['source'], 'held_candidate': manifest['candidate'], 'independent_review': {'path': str(D / 'independent-v1/final-review.json'), 'sha256': 'e734e2940f527868b561deec0ca7973b4f1e2a0091092e9e7d102d8cc3c75a9f'},
 'checked_files': dict(sorted(checked.items())), 'exact_one_literal_replacement': True, 'all_other_source_bytes_conserved': True, 'unchanged_scope_tag': 'archive87576.source_root_checked',
 'scope': 'Held source correction only. Both authenticated complete-map handoffs remain. Bounded regression uses a spy in place of the representation-map consumer; no provider, later_history or preparation execution is accepted.',
 'canonical_source_modified': False, 'dependent_source_pins_retargeted': False, 'combined_runtime_source_clearance_reissued': False, 'runtime_admission': False, 'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False}
p = C / 'persistent-string-promotion-v13-g7-anchor-key-repair-root-source-review-v1.json'
raw = (json.dumps(record, indent=2, sort_keys=True) + '\n').encode()
with p.open('xb') as f: f.write(raw); f.flush(); os.fsync(f.fileno())
print(json.dumps({'path': str(p), 'sha256': hashlib.sha256(raw).hexdigest(), 'checked_pin_count': len(checked), 'held_candidate_sha256': manifest['candidate']['sha256'], 'source_review_passed': True, 'runtime_admission': False, 'full_port_complete': False}, sort_keys=True))
