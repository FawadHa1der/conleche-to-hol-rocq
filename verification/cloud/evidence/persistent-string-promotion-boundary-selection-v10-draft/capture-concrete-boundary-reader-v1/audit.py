"""Bounded source/metadata inventory only; never imports or executes consumers."""
import ast
import hashlib
import json
from pathlib import Path

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
E = C / 'evidence'
D = E / 'persistent-string-promotion-boundary-selection-v10-draft'
HERE = D / 'capture-concrete-boundary-reader-v1'
checked = {}
checks = []

def need(value, label):
    assert value, label
    checks.append(label)

def read(path, digest):
    raw = path.read_bytes()
    need(len(raw) <= 16 * 2**20, 'bounded named metadata/source: ' + str(path))
    need(hashlib.sha256(raw).hexdigest() == digest, 'exact named SHA: ' + str(path))
    checked[str(path)] = digest
    return raw

def doc(path, digest):
    return json.loads(read(path, digest))

generation = doc(D / 'capture-packet-generation-v1/source-generation.json', '908680e5e0aa73e14fb7458566af2844f861f7a30def833fef4823223e2864ff')
need(len(generation['outputs']) == 6, 'exact six emitted source/inert-template outputs')
runtime_map = {}
for path, row in generation['outputs'].items():
    need(row['path'] == path, 'output key/path join: ' + path)
    raw = read(Path(path), row['sha256'])
    need(len(raw) == row['bytes'], 'emitted output length: ' + path)
    runtime_map[path] = row['sha256']

dependencies = {
    str(E / 'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py'): '5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71',
    str(C / 'persistent-string-promotion-boundary-builder-root-source-review-v8.json'): 'aba1a9306377b4ca93ca66ad98700e3af75688d872bf1d4377a90688fd625188',
    str(E / 'persistent-string-promotion-historical-representation-summary-source-v1/summary_contract.py'): '016d30d8b3769ffb3e23ef0d97faa4b4f91880ac1a1aa70bbd5a6944fae68277',
    str(E / 'persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1/fixed-policy-v4.json'): 'de41922a25350051238bf6a196da734f0f357e28d9cc8497442f0bb1d24b4d43',
}
for path, digest in dependencies.items():
    read(Path(path), digest)
    runtime_map[path] = digest
need(len(runtime_map) == 10, 'six packet members plus four explicit source dependencies')

binding_path = D / 'boundary-bindings.draft.json'
history_path = D / 'history-selection.json'
binding_sha = '7c89eb72c6d14d871fa3756b2d83594adf2ba1f0fa33ee58b042acfafe47721f'
history_sha = '43c0b071fc38fae02af18a60c8647ccf8656876e731bab831b46bc3a2e6dfbbc'
binding = doc(binding_path, binding_sha)
doc(history_path, history_sha)
need(len(binding['input_refs']) == 15714, 'binding declares exact existing SC count; payloads not read')
need(str(binding_path) not in runtime_map and str(history_path) not in runtime_map, 'binding/history are separate direct-read obligations')

source_dir = E / 'persistent-string-promotion-boundary-preparation-source-v9'
capture = (source_dir / 'prepare.py').read_text()
tree = ast.parse(capture)
source_review = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == 'source_review')
review_text = ast.get_source_segment(capture, source_review)
need("all(value['checked_files'].get(p)==d for p,d in pins.items())" in review_text, 'source_review is supplied-subset predicate')
need(len(source_review.body) == 3, 'source_review has exactly three checked predicates')
need("str(MATERIALIZER_REVIEW):MATERIALIZER_REVIEW_SHA,HISTORICAL_SUMMARY_SOURCE['path']:HISTORICAL_SUMMARY_SOURCE['sha256'],HISTORICAL_SUMMARY_POLICY['path']:HISTORICAL_SUMMARY_POLICY['sha256']},'capture runner')" in capture, 'actual runner checks the five exact source pins')
need("binding_raw=metadata_read(request['binding'])" in capture, 'binding independently authenticated at runner metadata read')

confirmer = (source_dir / 'acceptance/confirm-preparation.candidate.py').read_text()
need("selected_history=obj(E/'persistent-string-promotion-boundary-selection-v10-draft/history-selection.json','" + history_sha + "')" in confirmer, 'actual candidate directly reads selected history')
need("'checked_files':dict(sorted(checked.items()))" in confirmer, 'actual confirmer reports its entire direct-read map')
need("if type(descriptor)is dict and set(descriptor)=={'path','sha256'}:read(descriptor['path'],descriptor['sha256'])" in confirmer, 'request descriptors read at one level only')

source_pins = {
    str(E / 'persistent-string-promotion-final-boundary-review-source-v6/review.py'): '23384f1a1c7d68d1c478902d432be0b4e0c73d9b8d530f3542fa262dfdb10f68',
    str(E / 'persistent-string-promotion-final-boundary-review-root-launch-v8/issue-capsule.py'): 'e283c49485e00c3a28e6361d5cbba2e63fb008e4d76d64cc784f4a165de732b1',
    str(E / 'persistent-string-promotion-v13-downstream-summary-integration-source-v1/build.py'): '3a25e4cc1e7e5e7d0b2bccbd93294dcf1ad28482dc5608a3bb44ccb4d942289f',
    str(E / 'persistent-string-promotion-v13-control-adapter-source-v1/capsule-source-v1/READER_AUTHORITY_INVENTORY.json'): '01a33b752570efc8ed18b3f088fc746294089eb2a9ae91b31d2f92b227bac198',
}
texts = {path: read(Path(path), digest).decode() for path, digest in source_pins.items()}
boundary = texts[str(E / 'persistent-string-promotion-final-boundary-review-source-v6/review.py')]
issuer = texts[str(E / 'persistent-string-promotion-final-boundary-review-root-launch-v8/issue-capsule.py')]
need("all(pins.get(p)==d for p,d in review['checked_files'].items())" in boundary, 'boundary own root map is fully retained')
need("all(retained.pins.get(path)==digest for path,digest in value['checked_files'].items())" in boundary, 'accepted actual capture map is fully retained')
need("for path,digest in v['checked_files'].items():add(path,digest)" in issuer, 'issuer expands each named review map one level')
need("binding=retained.doc(capsule['original_binding'])" in boundary, 'boundary separately reads original binding')

mat_path = E / 'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py'
mat = mat_path.read_text()
need("memory.map(root['checked_files']);memory.map(plan['source_inputs']);memory.file(PYTHON,PYTHON_SHA)" in mat, 'MAT retains its distinct complete combined root and plan maps')
mat_review_path = C / 'persistent-string-promotion-boundary-builder-root-source-review-v8.json'
mat_review = json.loads(mat_review_path.read_text())
mat_map = mat_review['checked_files']
need(all(binding['input_refs'].get(p) == h for p, h in mat_map.items()), 'all existing MAT review checked pairs are already in SC metadata')
need(all(binding['input_refs'].get(p) == h for p, h in dependencies.items()), 'four direct source dependencies already selected in SC metadata')
post = str(E / 'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py')
need(binding['input_refs'].get(post) == '35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3', 'confirmer fixed post source already selected in SC metadata')

report = {
    'schema': 'capture_concrete_boundary_reader_static_inventory_v1',
    'issuer': 'source-only-child-review',
    'scope': 'ten-member concrete capture packet source-clearance map; no final U selection',
    'candidate_runtime_source_map': dict(sorted(runtime_map.items())),
    'separate_required_runtime_inputs': {str(binding_path): binding_sha, str(history_path): history_sha},
    'source_map_equation': 'six generated packet artifacts union {MAT source, MAT root, summary source, summary policy}',
    'capture_source_review_minimum_predicate_count': 5,
    'six_packet_artifact_coverage_is_explicit_review_scope_not_all_five_runtime_predicates': True,
    'binding_and_history_must_enter_later_actual_acceptance_map_and_U': True,
    'existing_mat_source_review_map_count_already_in_SC': len(mat_map),
    'offline_review_descriptors_are_not_implicitly_recursively_expanded': True,
    'all_explicit_selected_map_authorities_remain_whole': True,
    'checked_source_metadata': dict(sorted(checked.items())),
    'static_check_count': len(checks),
    'static_checks': checks,
    'actual_consumer_or_issuer_executed': False,
    'runtime_admission': False,
    'execution_authorization': False,
    'proof_acceptance': False,
    'full_port_complete': False,
}
raw = (json.dumps(report, sort_keys=True, indent=2) + '\n').encode()
out = HERE / 'inventory.json'
with out.open('xb') as stream:
    stream.write(raw)
print(json.dumps({'path': str(out), 'sha256': hashlib.sha256(raw).hexdigest(), 'checks': len(checks), 'source_metadata_files': len(checked), 'runtime_source_map_count': len(runtime_map), 'actual_consumer_or_issuer_executed': False}, sort_keys=True))
