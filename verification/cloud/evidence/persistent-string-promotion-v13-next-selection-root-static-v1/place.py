"""Root offline source clearance and exclusive placement of three held sources."""
import ast
import datetime
import hashlib
import json
import os
from pathlib import Path
import stat

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
E = C / 'evidence'
A = E / 'persistent-string-promotion-v13-next-selection-source-v1'
P = E / 'persistent-string-promotion-v13-next-selection-independent-v1'
HERE = Path(__file__).resolve().parent
checked = {}
buffers = {}

def need(value, why):
    if not value:
        raise ValueError(why)

def pairs(items):
    result = {}
    for key, value in items:
        need(key not in result, 'duplicate JSON key')
        result[key] = value
    return result

def decode(raw):
    return json.loads(raw, object_pairs_hook=pairs,
                      parse_constant=lambda x: (_ for _ in ()).throw(ValueError(x)))

def read(path, expected):
    path = Path(path)
    need(path.is_relative_to(C), 'finite repository source/metadata scope')
    before = path.lstat()
    need(stat.S_ISREG(before.st_mode) and before.st_nlink == 1 and before.st_size <= 16*2**20,
         'bounded regular single-link metadata')
    with path.open('rb') as stream:
        opened = os.fstat(stream.fileno())
        raw = stream.read(16*2**20+1)
        final = os.fstat(stream.fileno())
    after = path.lstat()
    identity = lambda s: (s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns)
    need(identity(before) == identity(opened) == identity(final) == identity(after), 'stable metadata identity')
    need(hashlib.sha256(raw).hexdigest() == expected, 'exact source/metadata SHA: '+str(path))
    need(str(path) not in checked or checked[str(path)] == expected, 'consistent metadata pin')
    checked[str(path)] = expected
    buffers[str(path)] = raw
    return raw

def ref(path, raw):
    return {'path': str(path), 'sha256': hashlib.sha256(raw).hexdigest()}

def write(path, raw):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    return ref(path, raw)

def save(path, value):
    return write(path, (json.dumps(value, indent=2, sort_keys=True, allow_nan=False)+'\n').encode())

author_freeze = decode(read(A/'static-source-freeze.json', 'a33a6844b7ac9100d489e1825d6aad0cfa6447f3e45ed60f50027b2dcfc3db5c'))
peer_freeze = decode(read(P/'freeze.json', 'ecba1401021564d3e4fa794b911f258d8bcace463225e1ac11afee1fd86aa8d0'))
manifests = []
for freeze in (author_freeze, peer_freeze):
    d = freeze['manifest']
    m = decode(read(d['path'], d['sha256']))
    manifests.append(m)
    for p, h in m['checked_files'].items():
        read(p, h)
author, peer = manifests
review = decode(read(P/'review-static.json', 'c00b9af380883cfd02a6e945fd1dce81e9d241b0f57883e18887a4a85b94fe37'))
source = author['selected_source']
need(source == review['source'] == peer['source'], 'identical selected source')
need(review['source_review_passed'] is True and review['blocking_findings'] == [], 'independent review passed')
need(review['check_count'] == 381 and review['semantic_rejection_count'] == 61, 'reviewed finite fixtures')
for flag in ('execution_authorization','proof_acceptance','full_port_complete',
             'actual_target_paths_written','active_concrete_planner_clearance_issued'):
    need(review[flag] is False, 'offline-only independent review: '+flag)
need(review['checked_files'] == {source['path']: source['sha256']}, 'offline audit is separate from active map')
raw_source = read(source['path'], source['sha256'])
tree = ast.parse(raw_source)
need(all(not isinstance(n, ast.ImportFrom) or n.module == 'pathlib' for n in tree.body), 'reviewed imports')
scope = {'__name__': 'root_reviewed_pure_retry_static'}
exec(compile(tree, source['path'], 'exec'), scope)
files, conservation = scope['build_static'](buffers)
expected = review['held_output_descriptors']
need(set(files) == set(expected) and expected == author['held_outputs'], 'exact three held outputs')
for p, b in files.items():
    need(len(b) == expected[p]['bytes'] and hashlib.sha256(b).hexdigest() == expected[p]['sha256'], 'independently reviewed exact output')
    need(not os.path.lexists(p), 'never overwrite a historical/source output')
need(conservation['all_six_review_slots_pending'] is True and conservation['new_proposal_has_no_current_absence_claim'] is True,
     'held configuration remains pending and makes no absence claim')
source_review_path = C/'persistent-string-promotion-v13-retry-static-root-source-review-v1.json'
generation_path = HERE/'source-generation.json'
offline_path = HERE/'offline-review.json'
for p in (source_review_path,generation_path,offline_path):
    need(not os.path.lexists(p), 'fresh root evidence path')
offline = save(offline_path, {
    'schema':'promotion_v13_retry_static_root_offline_audit_v1',
    'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'issuer':'root','checked_files':dict(sorted(checked.items())),
    'independent_review':ref(P/'review-static.json', buffers[str(P/'review-static.json')]),
    'source_review_passed':True,'blocking_findings':[],
    'scope':'Finite source/metadata review, no selected payload capture, source selection, process scan or runtime admission.',
    'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False,
})
clearance = save(source_review_path, {
    'schema':'promotion_v13_retry_static_root_source_review_v1',
    'issuer':'root','source':source,'checked_files':{source['path']:source['sha256']},
    'source_review_passed':True,'blocking_findings':[], 'offline_audit':offline,
    'scope':'Clears only pure static generation of three held source buffers. Concrete planner/source authority must follow actual placement.',
    'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False,
})
placed = {p:write(p,b) for p,b in files.items()}
generation = save(generation_path, {
    'schema':'promotion_v13_retry_static_root_source_generation_v1',
    'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'root_source_clearance':clearance,'offline_audit':offline,
    'source':source,'conservation':conservation,'actual_placed_files':placed,
    'actual_placement_completed':True,'actual_selection_or_payload_capture_executed':False,
    'concrete_planner_clearance_issued':False,
    'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False,
})
print(json.dumps({'root_source_clearance':clearance,'source_generation':generation,'placed_files':placed,
                  'offline_pin_count':len(checked),'full_port_complete':False},sort_keys=True))
