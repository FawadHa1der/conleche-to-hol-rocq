"""Bounded source-only review; writes this held packet, never canonical controls."""
import ast
import hashlib
import json
import os
import re
import stat
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
E = C / 'evidence'
O = E / 'persistent-string-promotion-v14-combined-peer-held-v1'
A = E / 'persistent-string-promotion-v13-combined-map-sufficiency-source-audit-v1'
H = E / 'persistent-string-promotion-v13-g7-coherent-route-source-v2'
G = E / 'persistent-string-promotion-v13-g7-anchor-key-repair-source-v1'
CP = H / 'concrete-independent-v1'
FUTURE_PEER = str(C / 'persistent-string-promotion-recovery-independent-source-review-v14.json')
FUTURE_ROOT = str(C / 'persistent-string-promotion-recovery-root-source-review-v14.json')
LIMIT = 16 * 1024 * 1024
allowed_suffixes = {'.v', '.py', '.json', '.md', '.txt'}
observed = {}
checks = []

def need(value, label):
    if not value:
        raise AssertionError(label)
    checks.append(label)

def sha(b):
    return hashlib.sha256(b).hexdigest()

def encode(d):
    return (json.dumps(d, ensure_ascii=True, allow_nan=False, sort_keys=True, separators=(',', ':')) + '\n').encode()

def pairs(rows):
    d = {}
    for k, v in rows:
        if k in d:
            raise ValueError('duplicate JSON key')
        d[k] = v
    return d

def parse(b):
    return json.loads(b, object_pairs_hook=pairs, parse_constant=lambda x: (_ for _ in ()).throw(ValueError(x)))

def inspect(p):
    p = Path(p)
    need(p.is_absolute() and '..' not in p.parts, 'canonical absolute source path ' + str(p))
    need(p.is_relative_to(R) or p.is_relative_to(Path('/workspace/.proof-native/linux-generated')), 'bounded source root ' + str(p))
    need(p.suffix in allowed_suffixes, 'allowed text source/metadata type ' + str(p))
    for q in [p, *p.parents]:
        s = q.lstat()
        need(not stat.S_ISLNK(s.st_mode), 'no symlink source component ' + str(q))
    s = p.lstat()
    need(stat.S_ISREG(s.st_mode) and s.st_nlink == 1 and 0 <= s.st_size <= LIMIT, 'bounded regular source file ' + str(p))
    return s

def identity(s):
    return (s.st_dev, s.st_ino, s.st_mode, s.st_nlink, s.st_size, s.st_mtime_ns, s.st_ctime_ns)

def raw(p, expected=None):
    p = Path(p)
    before = inspect(p)
    fd = os.open(p, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        opened = os.fstat(fd)
        need(identity(before) == identity(opened), 'source open identity ' + str(p))
        with os.fdopen(fd, 'rb', closefd=False) as f:
            b = f.read(LIMIT + 1)
        need(identity(opened) == identity(os.fstat(fd)), 'source read identity ' + str(p))
    finally:
        os.close(fd)
    need(identity(before) == identity(p.lstat()) and len(b) == before.st_size <= LIMIT, 'source post-read identity/length ' + str(p))
    b.decode('utf-8')
    need(b'\0' not in b, 'text source has no NUL ' + str(p))
    digest = sha(b)
    if expected is not None:
        need(isinstance(expected, str) and re.fullmatch('[0-9a-f]{64}', expected) is not None and digest == expected, 'exact source hash ' + str(p))
    item = {'sha256': digest, 'bytes': len(b)}
    if str(p) in observed:
        need(observed[str(p)] == item, 'consistent repeated source read ' + str(p))
    observed[str(p)] = item
    return b

def doc(p, expected=None):
    return parse(raw(p, expected))

def descriptor(p):
    p = str(p)
    return {'path': p, 'sha256': observed[p]['sha256']}

def write(name, value):
    b = encode(value)
    p = O / name
    with p.open('xb') as f:
        f.write(b)
    observed[str(p)] = {'sha256': sha(b), 'bytes': len(b)}
    return b

fixed = {
    'conditional_map_audit': (A/'review.json', '6766757f8285a1826653c50490bf70303af98db76796656009dc1b1a709648d4'),
    'conditional_map_audit_manifest': (A/'manifest.json', 'b2aae31440c66a2626d523f4ea5c55d426c7279aa274a5c4647041ceb1f40022'),
    'conditional_map_audit_freeze': (A/'freeze.json', '560774001d4f43f5204c2a9a9de4ae77095f36a43bb0cf3cfcf1697a748b3f78'),
    'canonical_source_generation': (E/'persistent-string-promotion-v13-g7-coherent-route-root-v1/generation.json', 'b9db2f3829c68602b3b97d4b02b131392dadbaadedbeb57ca334917fa1316a98'),
    'canonical_source_review': (CP/'review.json', '9ced6f60f200f3cca5d1087e20486f1c7f05235c80adc2054a0d8cede8206a5e'),
    'canonical_source_review_manifest': (CP/'source-manifest.json', '48a86889162d310a55642e88858ae8fa4c09d88f391e14ec7cde0a561d715892'),
    'canonical_source_review_freeze': (CP/'freeze.json', '175335daaf601f0106758bce1ec87bfb8cda07d36b1c2622a0cb5702d9f63880'),
    'inherited_combined_root_review': (C/'persistent-string-promotion-recovery-root-source-review-v13.json', '19a88b4ded215981b4eee45bab3c9187152f3fd0599ea607ccb02b261fd0552c'),
    'inherited_combined_peer_review': (C/'persistent-string-promotion-recovery-independent-source-review-v13.json', '6ab1a790d8219fcca4ccd64e9f76ee81f61186f8b50266230a8ba7753fe35968'),
    'repair_source_candidate': (G/'recovery_operational_v13.candidate.py', 'ce4f8d19603a8aebec602285b1224641dd70be29910693455839c80b878005bd'),
    'repair_source_manifest': (G/'source-manifest.json', 'a97111bc8821f427470de9ea5d15200f82cad7bce4e76b5771c6a1f2435af9ea'),
    'repair_source_freeze': (G/'freeze.json', '00835e3ba3a5390e5f70790c322d06e197bc9bd000dd35dcc36b7ec3c582697e'),
    'repair_independent_review': (G/'independent-v1/final-review.json', 'e734e2940f527868b561deec0ca7973b4f1e2a0091092e9e7d102d8cc3c75a9f'),
    'repair_root_review': (C/'persistent-string-promotion-v13-g7-anchor-key-repair-root-source-review-v1.json', '90fabf589cdeb5f728e1e65e56de567bd38590885d3a4278206901217cd1f5a8'),
    'component_recipe': (H/'independent-v1/combined-runtime-component-recipe-v2.json', 'd51de2af17eb9a62bddbf4f1fafdf34000a73ba18f1d9bc03d8aac2acac17d4d'),
}
docs = {}
for name, (p, digest) in fixed.items():
    b = raw(p, digest)
    if p.suffix == '.json':
        docs[name] = parse(b)
component = docs['component_recipe']['component_resolved_content_pin_predictions']
need(type(component) is dict and len(component) == 900, 'exact900 known component')
need(FUTURE_PEER not in component and FUTURE_ROOT not in component, 'no peer/root self cycle')
need(docs['component_recipe']['pending_descriptors'][0]['path'] == FUTURE_PEER, 'correct pending peer role')
need(docs['component_recipe']['pending_descriptors'][0]['sha256'] is None, 'historical component future hash remains unknown')
audit = docs['conditional_map_audit']
need(audit['audit_passed'] is True and audit['blocking_findings'] == [], 'source membership audit passed')
need(audit['conditional_combined_map_count'] == 901 and audit['additional_pairs_required_in_new_combined_map_by_audited_readers'] == {}, 'no omitted combined reader member')
need(audit['old_root_extras']['count'] == 378 and audit['old_root_extras']['all_retained_in_old_SC'] is True, 'old378 selection declaration retained')
for key in ['inherited_combined_root_review', 'inherited_combined_peer_review', 'repair_root_review']:
    need(docs[key]['source_review_passed'] is True and docs[key]['blocking_findings'] == [], 'inherited/repaired source review passed ' + key)
    need(docs[key]['proof_acceptance'] is False and docs[key]['full_port_complete'] is False, 'inherited no proof authority ' + key)
need(docs['repair_independent_review']['candidate_source_review_passed'] is True, 'independent exact literal repair reviewed')
need(docs['repair_root_review']['all_other_source_bytes_conserved'] is True and docs['repair_root_review']['exact_one_literal_replacement'] is True, 'one literal only repair')
generation = docs['canonical_source_generation']
concrete = docs['canonical_source_review']
need(generation['actual_source_files_written'] == 4 and generation['actual_source_bytes_written'] == 751528, 'actual canonical4 placement')
need(concrete['source_placement_review_passed'] is True and concrete['blocking_findings'] == [], 'actual canonical source peer passed')
need(concrete['all_actual_held_and_rederived_bytes_equal'] is True, 'actual held rederived bytes conserved')
need({p: d['sha256'] for p, d in generation['actual_outputs'].items()} == concrete['checked_files'], 'generation and exact concrete4 map join')
need(all(component.get(p) == h for p, h in concrete['checked_files'].items()), 'actual canonical4 included in900')
need(docs['canonical_source_review_freeze']['selected_review'] == descriptor(CP/'review.json'), 'concrete freeze joins actual peer')
need(docs['conditional_map_audit_freeze']['review']['sha256'] == fixed['conditional_map_audit'][1], 'audit freeze joins review')
for name in ['repair_source_candidate','repair_source_manifest','repair_source_freeze','repair_independent_review','repair_root_review']:
    need(str(fixed[name][0]) not in component, 'new repair provenance stays offline ' + name)

# Inspect every declared canonical leaf before opening any of the900 leaves.
inventory_stats = {p: inspect(p) for p in sorted(component)}
need(sum(s.st_size for s in inventory_stats.values()) <= 64 * 1024 * 1024, 'aggregate bounded text source bytes')
for p, digest in sorted(component.items()):
    raw(p, digest)
source_inventory = {p: observed[p] for p in sorted(component)}
need(len(source_inventory) == 900, 'all900 current canonical source bytes authenticated')
planpath = C/'persistent-string-promotion-launcher-candidate-v14.json'
plan = doc(planpath, concrete['checked_files'][str(planpath)])
need(len(plan['source_inputs']) == 893 and all(component.get(p) == h for p,h in plan['source_inputs'].items()), 'all893 plan source pins selected')
recipe = doc(plan['current_recipe']['path'], plan['current_recipe']['sha256'])
moduleplan = doc(recipe['plan']['path'], recipe['plan']['sha256'])
modulepins = doc(recipe['pins']['path'], recipe['pins']['sha256'])
current = {str(R/row['path']): row['sha256'] for row in moduleplan['modules'].values()}
need(len(current) == len(modulepins) == 694, 'exact694 current module domain')
need(all(row['sha256'] == modulepins[name] for name,row in moduleplan['modules'].items()), 'module indexed source pins exact')
need(all(component.get(p) == h and source_inventory[p]['sha256'] == h for p,h in current.items()), 'all current694 source bytes exact')
for name in ['guard','outer']:
    source = concrete['actual_source_outputs_read'][name]
    old_path = E / ('run-persistent-string-promotion-guard-v13.py' if name == 'guard' else 'launch-persistent-string-promotion-actual-v13.py')
    old = raw(old_path)
    new = raw(source['path'], source['sha256'])
    def bodies(b):
        text = b.decode()
        return {n.name: ast.get_source_segment(text,n) for n in ast.parse(text).body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef,ast.ClassDef))}
    need(bodies(old) == bodies(new), 'all actual '+name+' function/class source bytes conserved')
helper = concrete['actual_source_outputs_read']['helper']
need(raw(helper['path'], helper['sha256']) == raw(*fixed['repair_source_candidate']), 'canonical helper equals exact reviewed repair')
need(all(x['missing_or_conflicting_selected_pairs'] == {} and x['checked_map_not_replaced_by901'] is True for x in audit['separate_historical_closures']), 'inherited maps retain full source obligation')

inventory = {
    'schema': 'promotion_v14_combined_peer_bounded_source_hash_inventory_v1',
    'checked_files': source_inventory,
    'checked_file_count': 900,
    'checked_file_bytes': sum(d['bytes'] for d in source_inventory.values()),
    'suffix_counts': dict(sorted(Counter(Path(p).suffix for p in component).items())),
    'current_module_source_count': 694,
    'current_module_source_bytes_authenticated': True,
    'observation': 'Bounded ordinary UTF-8 source/metadata bytes only. This is not a proof-object, archive, physical SC capture, process-absence or runtime-read observation.',
    'canonical_four': concrete['actual_source_outputs_read'],
    'source_review_inputs': {p:d for p,d in observed.items() if p not in component},
    'source_checks_passed': len(checks),
    'operational_sources_imported_or_executed': False,
    'proof_binary_or_archive_read': False,
    'execution_authorization': False, 'runtime_admission': False,
    'proof_acceptance': False, 'full_port_complete': False,
}
write('source-hash-inventory.json', inventory)
provenance = {k: descriptor(p) for k,(p,h) in fixed.items()}
provenance['bounded_source_hash_inventory'] = descriptor(O/'source-hash-inventory.json')
need(len(provenance) == 16, 'closed offline16 provenance')
scope = {
    'review': 'Combined concrete source composition and exact conserved-reader map membership only; inherited reviews plus reviewed one-literal repair and actual four-source placement.',
    'checked_map_role': 'Exactly900 known source/control pins, excluding this peer and the future root; root adds this actual peer digest to form901.',
    'source_file_count_authenticated': 900,
    'current694_source_bytes_authenticated': True,
    'old378_extra_pairs_retained_in_old_SC_declaration': True,
    'all_old15721_physical_selection_pairs_must_remain': True,
    'separate_historical_map_counts': [30, 61, 986],
    'separate_post_capture_map_counts': [41, 45],
    'original583_and577reuse117fresh_obligations_unchanged': True,
    'full_historical_and_representation_obligations_unchanged': True,
    'final_boundary_source_clearance_map_is_separate': True,
    'new_repair_provenance_five_stay_offline': True,
    'canonical_peer_or_root_placed_by_this_review': False,
    'MAT9_finalized_or_reviewed': False,
    'actual_current_capture_performed': False,
    'final_U_or_phase_budget_fit_established': False,
    'runtime_or_proof_sources_executed': False,
    'proof_binary_or_archive_read': False,
    'physical_SC_capture_or_current_identity_or_absence_authority': False,
}
peer = {
    'schema': 'persistent_string_promotion_recovery_independent_source_review_v13',
    'reviewer': 'boundary_wrapper_recovery',
    'recorded_utc': datetime.now(timezone.utc).isoformat(),
    'source_review_passed': True,
    'blocking_findings': [],
    'checked_files': dict(sorted(component.items())),
    'scope': scope,
    'offline_source_review_provenance': provenance,
    'execution_authorization': False, 'runtime_admission': False,
    'proof_acceptance': False, 'full_port_complete': False,
}
held = write('combined-peer.held.json', peer)
write('provenance.json', provenance)
print(json.dumps({'held_peer': {'path': str(O/'combined-peer.held.json'), 'sha256':sha(held), 'bytes':len(held)},
    'source_inventory':descriptor(O/'source-hash-inventory.json'),
    'checked_files':900,'source_bytes':inventory['checked_file_bytes'],'current_modules':694,
    'source_checks':len(checks),'canonical_target_writes':False,'runtime_admission':False,'full_port_complete':False},sort_keys=True))
