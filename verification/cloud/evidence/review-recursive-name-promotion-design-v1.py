#!/usr/bin/env python3
"""Independent source/hash review; reads source and frozen records, never proof tools."""
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import subprocess

ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = ROOT / 'verification/cloud'
UPSTREAM = Path('/workspace/upstream-con-agua')
GENERATED = Path('/workspace/.proof-native/linux-generated')
DEST = CLOUD / 'evidence/recursive-name-promotion-design-independent-review-v1'
DOC = CLOUD / 'RECURSIVE_NAME_PROMOTION_DESIGN_INDEPENDENT_REVIEW_V1.md'
REVIEW = CLOUD / 'recursive-name-promotion-design-independent-review-v1.json'

def digest(data):
    return hashlib.sha256(data).hexdigest()

def read_source(path):
    path = Path(path)
    assert path.suffix in ('.v', '.lean')
    assert path.is_relative_to(ROOT) or path.is_relative_to(UPSTREAM) or (
        path.is_relative_to(GENERATED) and path.suffix == '.v')
    return path.read_bytes()

def sha(path):
    return digest(Path(path).read_bytes())

def write_new(path, obj):
    with Path(path).open('x') as stream:
        stream.write(json.dumps(obj, indent=2, sort_keys=True) + '\n')

expected = {
    'RECURSIVE_NAME_PROMOTION_DESIGN_V1.md': '9eb101e16da213f084db6a976143feb31a406ac39db6111314fe4221af371eed',
    'recursive-name-promotion-design-v1.json': '594f22f787115b01eaf5e5a828fea79ba14f0fd9829091c8bb5c694782b3eac2',
    'evidence/recursive-name-promotion-design-v1/manifest.json': '4ee82ceb441fcccdedde644cfee760dcb6201be9fa472970c3fca31b9cd69490',
    'evidence/recursive-name-promotion-design-v1/source-anchors.json': '4190ec0b0b218fede9d1717ef44f5f47875aff06c6e71760d69728093ce9bdc1',
}
assert not DEST.exists() and not REVIEW.exists()
assert DOC.is_file()
for relative, value in expected.items():
    assert sha(CLOUD / relative) == value, relative

anchor = json.loads((CLOUD / 'evidence/recursive-name-promotion-design-v1/source-anchors.json').read_bytes())
inventory = json.loads((CLOUD / 'evidence/recursive-name-promotion-design-v1/inputs-before.json').read_bytes())
assert inventory == json.loads((CLOUD / 'evidence/recursive-name-promotion-design-v1/inputs-after.json').read_bytes())
source_before = {}
for path, value in inventory['source_sha256'].items():
    actual = digest(read_source(path))
    assert actual == value, path
    source_before[path] = actual
control_before = {}
for path, value in inventory['control_sha256'].items():
    assert Path(path).is_relative_to(ROOT)
    actual = sha(path)
    assert actual == value, path
    control_before[path] = actual
for relative, value in expected.items():
    control_before[str(CLOUD / relative)] = value
for relative, value in json.loads((CLOUD / 'evidence/recursive-name-promotion-design-v1/manifest.json').read_bytes())['files'].items():
    path = ROOT / relative
    assert path.is_relative_to(ROOT) and sha(path) == value
    control_before[str(path)] = value

# Independent check: each published excerpt is an exact prefix of its recorded
# source line, and its stored digest matches its bytes. No preparer is imported.
declaration_checks = []
for item in anchor['rocq_declarations']:
    data = read_source(item['path'])
    assert digest(data) == item['file_sha256']
    text = data.decode()
    excerpt = item['statement']
    start = sum(len(line) for line in text.splitlines(keepends=True)[:item['start_line'] - 1])
    assert text[start:].startswith(excerpt), item['declaration']
    assert digest(excerpt.encode()) == item['statement_sha256']
    declaration_checks.append({'declaration': item['declaration'], 'path': item['path'],
                               'start_line': item['start_line'], 'exact_statement': True})

upstream_checks = []
for item in anchor['upstream']:
    path = Path(item['path'])
    relative = str(path.relative_to(UPSTREAM))
    data = read_source(path)
    pinned = subprocess.run(['git', '-C', str(UPSTREAM), 'show', anchor['con_agua_commit'] + ':' + relative],
                            check=True, capture_output=True).stdout
    assert data == pinned and digest(data) == item['sha256'], relative
    text = data.decode()
    for entry in item['declarations']:
        start = sum(len(line) for line in text.splitlines(keepends=True)[:entry['start_line'] - 1])
        assert text[start:].startswith(entry['source_excerpt']), entry['declaration']
        assert digest(entry['source_excerpt'].encode()) == entry['source_excerpt_sha256']
    upstream_checks.append({'path': str(path), 'sha256': digest(data),
                            'pinned_commit': anchor['con_agua_commit'], 'matches_git_blob': True,
                            'declaration_excerpts_checked': len(item['declarations'])})

generated_checks = []
for item in anchor['generated_source']:
    data = read_source(item['path'])
    assert digest(data) == item['sha256']
    text = data.decode()
    for entry in item['declarations']:
        start = sum(len(line) for line in text.splitlines(keepends=True)[:entry['start_line'] - 1])
        assert text[start:].startswith(entry['source_excerpt']), entry['declaration']
        assert digest(entry['source_excerpt'].encode()) == entry['source_excerpt_sha256']
        binding = '("' + entry['source_name'] + '",' + entry['declaration'] + ')'
        assert binding in text, binding
        generated_checks.append({'source_name': entry['source_name'], 'declaration': entry['declaration'],
                                 'path': item['path'], 'file_sha256': digest(data),
                                 'exact_excerpt': True, 'source_name_binding_present': True})

plan = json.loads((CLOUD / 'persistent-string-promotion-linux-dependencies-v1.json').read_bytes())
pins = json.loads((CLOUD / 'persistent-string-promotion-linux-source-pins-v1.json').read_bytes())
assert plan['module_count'] == len(plan['modules']) == len(pins) == 694
for name, item in plan['modules'].items():
    path = str((ROOT / item['path']).resolve())
    assert source_before[path] == item['sha256'] == pins[name], name

supplemental_ranges = {
    'AguaLFrontSparsePutHit.v': [(13, 30)],
    'AguaLFrontSparseOverwrite.v': [(20, 28)],
    'AguaLArenaMemoHitSlot.v': [(14, 19)],
    'AguaLArenaMemoPutCode.v': [(29, 33)],
    'AguaLArenaMemoValueWrite.v': [(11, 11), (35, 39), (53, 61)],
    'AguaLFrontTableOverwrite.v': [(11, 11)],
    'AguaLArenaTypedNameStringBytes.v': [(107, 120), (155, 164)],
    'AguaLArenaTypedNameNumberProjection.v': [(146, 156)],
    'AguaLTypedNameNumberInternActual.v': [(98, 108)],
    'AguaLTypedNameNumberInternModel.v': [(30, 46), (61, 71)],
}
supplemental = []
for filename, ranges in supplemental_ranges.items():
    path = ROOT / 'rocq' / filename
    data = read_source(path)
    source_before[str(path)] = digest(data)
    lines = data.decode().splitlines(keepends=True)
    supplemental.append({'path': str(path), 'sha256': digest(data), 'excerpts': [
        {'start_line': first, 'end_line': last, 'text': ''.join(lines[first-1:last]),
         'sha256': digest(''.join(lines[first-1:last]).encode())} for first, last in ranges]})

DEST.mkdir()
write_new(DEST / 'inputs-before.json', {'source_sha256': source_before, 'control_sha256': control_before})
write_new(DEST / 'source-checks.json', {
    'schema': 'recursive_name_promotion_independent_source_checks_v1',
    'scope': 'Source statements, body excerpts, source hashes and pinned Git blobs only; no elaboration, compiler or kernel result.',
    'rocq_declarations': declaration_checks, 'upstream': upstream_checks,
    'generated_declarations': generated_checks, 'supplemental_source': supplemental,
    'frozen694_source_hashes_match_plan_and_pins': True,
    'frozen_control_inventory_match': True, 'proof_acceptance': False,
    'full_port_complete': False,
})
source_after = {path: digest(read_source(path)) for path in source_before}
control_after = {path: sha(path) for path in control_before}
assert source_after == source_before and control_after == control_before
write_new(DEST / 'inputs-after.json', {'source_sha256': source_after, 'control_sha256': control_after})
write_new(REVIEW, {
    'schema': 'recursive_name_promotion_design_independent_review_v1',
    'recorded_utc': datetime.now(timezone.utc).isoformat(),
    'reviewer': '/root/promotion_design_review',
    'verdict': 'source_design_supported_with_required_implementation_obligations',
    'blocking_design_defects_found': [],
    'scope': 'Independent review of design and source correspondence; no implementation or proof acceptance.',
    'reviewed_design': {str(CLOUD / path): value for path, value in expected.items()},
    'review_document': {'path': str(DOC), 'sha256': sha(DOC)},
    'source_evidence': {'path': str(DEST / 'source-checks.json'), 'sha256': sha(DEST / 'source-checks.json')},
    'validated_counts': {'frozen_closure_sources': 694, 'original_source_inventory': len(inventory['source_sha256']),
                         'original_frozen_controls': len(inventory['control_sha256']),
                         'rocq_declarations': len(declaration_checks), 'pinned_upstream_files': len(upstream_checks),
                         'generated_declarations': len(generated_checks),
                         'supplemental_source_files': len(supplemental)},
    'second_probe_hit_update': {
        'actual_behavior': 'found!=0 skips fresh-key/growth then writes supplied r to current slot value; it returns zero while promote_n returns r',
        'existing_logical_bridge': 'AguaLFrontSparsePutHit.front_sparse_put_hit',
        'logical_result': 'bindFront sparse (encode h) (encode r)',
        'new_obligations': ['typed handle codec/word-map bridge', 'NamePromotionMemoSound update and frame', 'schema146 store/pool/other-memo frame'],
        'second_probe_miss_assumed': False, 'old_result_equality_assumed': False,
    },
    'implementation_frontier': ['F1 overlay and canonical-denotation companions',
        'F2 numeric eleven-WF/table projection and WF-free actual bracket',
        'F3 anonymous exact-store bracket', 'F4 codec/memo updates and frames',
        'F5 exact guarded readers and saved-query transport', 'F6 typed checked recursion',
        'F7 literal finite call decomposition', 'F8 simultaneous actual promote_n/pn_arm success',
        'F9 actual clear/entry and separate level/four-store lift'],
    'recommended_next_minimal_source_increment': 'New F1 companion module only: old-view canonical-denotation transport plus persistent checked numbers-fit/strings-valid preservation; leave all 694 sources immutable. Follow with separately reviewed F2/F3 brackets.',
    'required_precision': ['memo insertion means overwrite when already present',
        'pn_arm auxiliary theorem must state its arm computation and source-fuel convention, with scratch-only context if restricted to internal calls',
        'persistent numeric interner must use original eleven-WF plus WF-free physical outcome, never full NWFAt on cleared image',
        'empty-map physical representation must be constructed or exposed explicitly; epoch clear needs actual composition',
        'all stronger liveness/denotation and fit/validity invariants remain explicit and are proved inductively'],
    'open_obligations': ['all proposed new proof implementation and independent kernel checks',
        'full AM/error identity', 'four-store synchronized flags/relations',
        'source/native sufficient fuel and successful allocation/resource construction',
        'physical scratch drop/reset, saved top, generations and epoch behavior',
        'PromoteL/lists/expressions composition', 'compiler/ABI/instruction encoding/ISA/native endpoint',
        'final recursive audits and full-port gate'],
    'existing_sources_edited': False, 'frozen_sources_and_controls_unchanged': True,
    'compiler_coqdep_kernel_hol_native_tools_executed': False,
    'proof_lock_acquired': False, 'live_build_prefix_object_artifact_or_output_reads': False,
    'anchored_reconstructed_generated_v_source_reads': True,
    'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False,
})
files = [DOC, REVIEW, Path(__file__), *sorted(DEST.iterdir())]
write_new(DEST / 'manifest.json', {
    'schema': 'recursive_name_promotion_design_independent_review_freeze_v1',
    'files': {str(path.relative_to(ROOT)): sha(path) for path in files},
    'proof_acceptance': False, 'execution_authorization': False, 'full_port_complete': False,
})
print(json.dumps({'review': str(REVIEW), 'review_sha256': sha(REVIEW),
                  'manifest': str(DEST / 'manifest.json'), 'manifest_sha256': sha(DEST / 'manifest.json'),
                  'source_counts': {'rocq': len(declaration_checks), 'upstream_files': len(upstream_checks),
                                    'generated': len(generated_checks), 'frozen_sources': len(plan['modules'])}}, sort_keys=True))
