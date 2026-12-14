"""Authenticate finite planning inputs and seal a source-only dependency note."""
import ast
import hashlib
import json
from pathlib import Path

C = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
E = C / 'evidence'
G = E / 'persistent-string-promotion-v13-g7-anchor-key-repair-source-v1'
D = E / 'persistent-string-promotion-boundary-selection-v11-draft'
checked = {}

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def read(path, expected):
    with path.open('rb') as stream:
        raw = stream.read(16 * 2**20 + 1)
    assert len(raw) <= 16 * 2**20 and sha(raw) == expected
    checked[str(path)] = expected
    return raw

def enc(value):
    return (json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + '\n').encode()

def write(name, value):
    with (G / name).open('xb') as stream:
        stream.write(value)

def assigned(raw, name):
    nodes = [n for n in ast.parse(raw).body if isinstance(n, ast.Assign)
             and len(n.targets) == 1 and isinstance(n.targets[0], ast.Name) and n.targets[0].id == name]
    assert len(nodes) == 1
    return ast.literal_eval(nodes[0].value)

report = json.loads(read(G / 'regression.json', '077d4649b254086f427a62eada98a1a4bfd99daad3341a77acf83c257bc87360'))
read(G / 'freeze.json', '00835e3ba3a5390e5f70790c322d06e197bc9bd000dd35dcc36b7ec3c582697e')
read(G / 'independent-v1/final-review.json', 'e734e2940f527868b561deec0ca7973b4f1e2a0091092e9e7d102d8cc3c75a9f')
read(G / 'independent-v1/final-freeze.json', 'e7ca4b536c1e2186b5fced2250152e4223e33118274a997ccf67bc5d45edb1d8')
mat_path = E / 'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py'
mat = read(mat_path, '5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71')
sources = assigned(mat, 'SOURCES')
observed = {}
for role in ('plan', 'guard', 'outer', 'helper', 'source_root', 'source_peer', 'source_migration', 'prepared_context'):
    path, digest = sources[role]
    observed[role] = read(Path(path), digest)
plan = json.loads(observed['plan'])
assert plan['modules']['recovery'] == {'path': sources['helper'][0], 'sha256': sources['helper'][1]}
assert all(sources[role][0] not in plan['source_inputs'] for role in ('plan', 'guard', 'outer', 'source_root', 'source_peer'))
assert plan['historical_representation']['source_clearance_context']['helper']['sha256'] == sources['helper'][1]
configuration = json.loads(read(D / 'source-resolution-observation-v1/configuration.resolved.json', '1d47ddd19af8d8aacbdc5465e6a2eed2797fe0e27140be6a7218f1d43e75fa46'))
anchors = configuration['known_source_anchors']
for key in ('materializer_root', 'materializer_peer', 'downstream_builder', 'collector_root'):
    ref = anchors[key]
    observed[key] = read(Path(ref['path']), ref['sha256'])
collector_root = json.loads(observed['collector_root'])
collector_ref = collector_root['source']
collector = read(Path(collector_ref['path']), collector_ref['sha256'])
assert b'recovery-gate-source-v10/recovery_operational_v10.py' in collector
assert b'persistent-string-promotion-boundary-bindings-v10/preparation-result.json' in collector
assert sources['helper'][0].encode() not in collector and str(mat_path).encode() not in collector
capture = read(E / 'persistent-string-promotion-boundary-preparation-source-v10/prepare.py', '78f0b3b4eb7cdfa012a45ffc15b0eb14be448e389ceaaf38d9f003f648748214')
assert str(mat_path).encode() in capture
generic = observed['downstream_builder'].decode()
assert "('MATERIALIZER', deps['materializer'])" in generic
assert "need(sources['builder'] == deps['materializer']" in generic
assert "controls[p] = h" in generic

proposed = {
    'helper': str(E / 'persistent-string-promotion-recovery-gate-source-v14/recovery_operational_v14.py'),
    'plan': str(C / 'persistent-string-promotion-launcher-candidate-v14.json'),
    'outer': str(E / 'launch-persistent-string-promotion-actual-v14.py'),
    'guard': str(E / 'run-persistent-string-promotion-guard-v14.py'),
    'combined_peer': str(C / 'persistent-string-promotion-recovery-independent-source-review-v14.json'),
    'combined_root': str(C / 'persistent-string-promotion-recovery-root-source-review-v14.json'),
    'materializer': str(E / 'persistent-string-promotion-boundary-builder-source-v9/materialize_boundary.py'),
    'materializer_peer': str(C / 'persistent-string-promotion-boundary-builder-independent-source-review-v9.json'),
    'materializer_root': str(C / 'persistent-string-promotion-boundary-builder-root-source-review-v9.json'),
    'selection_draft': str(E / 'persistent-string-promotion-boundary-selection-v12-draft'),
    'path_proposal': str(E / 'persistent-string-promotion-v13-root-path-proposal-v3/paths.json'),
    'capture_attempt': str(E / 'persistent-string-promotion-boundary-preparation-v12'),
    'capture_source': str(E / 'persistent-string-promotion-boundary-preparation-source-v11'),
    'capture_root': str(C / 'persistent-string-promotion-boundary-preparation-root-source-review-v11.json'),
    'capture_launch': str(E / 'persistent-string-promotion-boundary-preparation-root-launch-v12'),
    'capture_request': str(C / 'persistent-string-promotion-boundary-preparation-root-disposition-v12.json'),
    'capture_contract': str(E / 'persistent-string-promotion-boundary-preparation-acceptance-contract-v12.json'),
}
dependencies = {
    'helper': [], 'plan': ['helper'], 'outer': ['plan'], 'guard': ['plan', 'outer', 'helper'],
    'combined_peer': ['plan', 'outer', 'guard', 'helper'],
    'combined_root': ['combined_peer', 'plan', 'outer', 'guard', 'helper'],
    'materializer': ['combined_root', 'combined_peer', 'plan', 'outer', 'guard', 'helper'],
    'materializer_peer': ['materializer'], 'materializer_root': ['materializer', 'materializer_peer'],
    'selection_and_binding': ['materializer', 'materializer_peer', 'materializer_root', 'combined_root', 'combined_peer'],
    'capture_and_controls': ['selection_and_binding', 'materializer', 'materializer_peer', 'materializer_root'],
}
done = set()
for role, refs in dependencies.items():
    assert all(ref in done for ref in refs)
    done.add(role)
note = (G / 'follow-on-plan.md').read_bytes()
checked[str(G / 'follow-on-plan.md')] = sha(note)
checked[str(G / 'seal-follow-on-plan.py')] = sha((G / 'seal-follow-on-plan.py').read_bytes())
value = {
    'schema': 'promotion_v13_g7_anchor_key_repair_follow_on_source_plan_v1',
    'proposed_paths': proposed,
    'proposed_paths_observed_absent_or_reserved': False,
    'future_source_hashes': {role: None for role in proposed},
    'candidate_content_sha256': report['candidate']['sha256'],
    'root_successor_placement_performed': False,
    'generation_dependencies_in_topological_order': dependencies,
    'active_schemas_remain_v13': True,
    'preparation_only_shortcut_is_final_route_clearance': False,
    'coherent_route_before_production_preparation_recommended': True,
    'retain_exact_collector': collector_ref,
    'reuse_generic_downstream_builder': anchors['downstream_builder'],
    'destination_proposal_retained_subject_to_root_absence_check': str(E / 'persistent-string-promotion-boundary-bindings-v10'),
    'retained_original_selection_count': 15721,
    'retained_original_selection_bytes': 1879160269,
    'future_selection_count': None, 'future_selection_bytes': None,
    'ordinary_history_job_count_unchanged': 13,
    'capture_failures_are_control_jobs_only': True,
    'phase_contracts': {'initial_SC_count': 'N_SC < 16384; H reserved', 'later_U_count': 'N_U <= 16382; K and R reserved', 'all_other_caps_unchanged': True},
    'no_future_map_may_include_its_dependent_source_hash': True,
    'old_source_and_review_maps_retained_as_exact_historical_obligations': True,
    'offline_review_provenance_separate_from_operational_checked_maps': True,
    'checked_files': checked,
    'recursive_dependency_audit_complete': False,
    'runtime_or_provider_executed': False,
    'source_only': True, 'execution_authorization': False,
    'proof_acceptance': False, 'full_port_complete': False,
}
data = enc(value)
write('follow-on-plan.json', data)
freeze = {
    'schema': 'promotion_v13_g7_anchor_key_repair_follow_on_plan_freeze_v1',
    'plan': {'path': str(G / 'follow-on-plan.json'), 'sha256': sha(data)},
    'own_packet_allowlist': [str(G / name) for name in ('follow-on-plan.md', 'seal-follow-on-plan.py', 'follow-on-plan.json', 'follow-on-plan-freeze.json', 'follow-on-plan-tool-return.json')],
    'source_only': True, 'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False,
}
frozen = enc(freeze)
write('follow-on-plan-freeze.json', frozen)
print(json.dumps({'plan_sha256': sha(data), 'freeze_sha256': sha(frozen), 'checked_pin_count': len(checked), 'proposed_path_count': len(proposed), 'proposed_paths_observed_absent': False, 'full_port_complete': False}, sort_keys=True))
