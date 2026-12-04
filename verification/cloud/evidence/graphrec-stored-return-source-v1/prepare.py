#!/usr/bin/env python3
"""Source/metadata checks only; no compiler, HOL, process, or lock calls."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[4]
HERE = Path(__file__).resolve().parent
PARENT = ROOT / 'verification/cloud/hol-graphrec-exact-replay-map-v1.json'
PARENT_SHA = 'e277a467e706ac7774811ced48d57fc28d38585df6f0f84560817991bf22d7ba'
SOURCE = ROOT / 'hol-light/source_recursor_stored_return.ml'
SCOPE = ROOT / 'verification/cloud/HOL_GRAPHREC_STORED_RETURN_SCOPE_V1.md'
UNIT = 'Source_recursor_stored_return'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_new(path, data):
    with path.open('x') as stream:
        stream.write(json.dumps(data, indent=2) + '\n')


assert sha(PARENT) == PARENT_SHA
parent = json.loads(PARENT.read_text())
nodes = parent['units']
assert len(nodes) == 2158
for row in nodes:
    assert sha(ROOT / row['source']) == row['source_sha256'], row['unit']
text = SOURCE.read_text()
assert text.count('= prove\n') == 1
assert len(re.findall(r'let SOURCE_STORED_RECURSOR_INPUT_RETURN = prove', text)) == 1
assert not re.search(r'\b(new_axiom|new_definition|new_recursive_definition|mk_thm|ACCEPT_TAC|CHEAT_TAC|ASSUME)\b', text)
assert 'source_core' not in text and 'source_pureKnot' not in text
opens = re.findall(r'^open (\w+);;', text, re.M)
assert opens == ['Con_leche', 'Source_recursor_stored_indices',
                 'Source_recursor_major_grading', 'Source_recursor_typed_carrier',
                 'Source_recursor_input_fit']
known = {row['unit'] for row in nodes} | set(parent['historical_reference_baseline_units'])
assert set(opens) <= known
assert UNIT not in known
row = {
    'unit': UNIT, 'source': str(SOURCE.relative_to(ROOT)),
    'source_sha256': sha(SOURCE), 'kind': 'new_source_only_reverse_generated_input_correspondence',
    'explicit_source_opens_in_order': opens,
    'conservative_dependencies': opens,
    'recorded_additional_compile_opens': None,
    'full_compile_namespace_reconstructed': False,
    'actual_object_dependencies_available': False,
    'compiled_or_kernel_accepted_by_this_map': False,
}
order = parent['conservative_topological_order_not_launch_order'] + [UNIT]
index = {name: i for i, name in enumerate(order)}
baseline = set(parent['historical_reference_baseline_units'])
for node in nodes + [row]:
    assert all(dep in baseline or index[dep] < index[node['unit']]
               for dep in node['conservative_dependencies'])
upstream = Path('/workspace/upstream-con-leche')
anchors = [
    ('ConLeche/SetModel/GraphRec.lean', [174, 198]),
    ('ConLeche/Model/Inductives/ClassRecKit.lean', [18, 24, 140, 151]),
    ('ConLeche/Model/Inductives/BlockRecGraph.lean', [75, 92]),
]
prior_sources = [
    'source_recursor_fitted_domain.ml',
    'source_anyfuel_container_history_actual_graph_kit_from_inputs_exact.ml',
    'source_anyfuel_full_declaration_literal.ml',
    'source_anyfuel_history_run_literal.ml',
    'source_actual_cached_indexed_production.ml',
]
plan = {
    'status': 'source_only_conservative_map_not_executable_or_accepted',
    'full_port_complete': False, 'proof_acceptance': False,
    'compiler_executed': False, 'HOL_executed': False,
    'new_mathematical_source_authored': True,
    'parent_map': str(PARENT.relative_to(ROOT)), 'parent_map_sha256': PARENT_SHA,
    'parent_rows_byte_value_preserved': True,
    'parent_source_hashes_rechecked': len(nodes),
    'targets': parent['targets'] + [UNIT],
    'local_new_exports': ['SOURCE_STORED_RECURSOR_INPUT_RETURN'],
    'historical_reference_baseline_units': parent['historical_reference_baseline_units'],
    'reference_baseline_is_fresh_acceptance': False,
    'source_node_count': len(nodes) + 1,
    'conservative_topological_order_not_launch_order': order,
    'units': nodes + [row],
    'unknown_dependency_nodes': [],
    'runtime_budget': None, 'compile_commands': None,
    'scope': {'path': str(SCOPE.relative_to(ROOT)), 'sha256': sha(SCOPE)},
    'upstream_commit': 'e3fd221f1e43826653e210ff725fb2cc3e0d93f0',
    'upstream_anchors': [{'path': str(upstream / name), 'sha256': sha(upstream / name),
                         'relevant_lines': lines} for name, lines in anchors],
    'existing_source_only_routes_not_freshly_accepted': [
        {'path': 'hol-light/' + name, 'sha256': sha(ROOT / 'hol-light' / name)}
        for name in prior_sources],
    'limits': [
        'Incoming installed-model/metadata, graded generated type and fitting prefix remain explicit.',
        'Stored index fit and carrier membership specify the input being transported.',
        'Generated index fit, lengths and major grading are derived; no whole-kit/fold endpoint premise.',
        'No unrestricted whole-union equality, five-law kit, call/decoding transport or declaration fold proved.',
        'The theorem is fuel-parametric by independence, not a production execution correspondence.',
        'Fresh namespace/object reconstruction, reviewed resources and exact export/state audit still required.',
    ],
}
plan_path = ROOT / 'verification/cloud/hol-graphrec-stored-return-source-plan-v1.json'
write_new(plan_path, plan)
for path in [SOURCE, SCOPE, PARENT]:
    with (HERE / path.name).open('xb') as stream:
        stream.write(path.read_bytes())
manifest = {
    'status': 'frozen_source_preparation_only',
    'source': {'path': str(SOURCE.relative_to(ROOT)), 'sha256': sha(SOURCE)},
    'scope': {'path': str(SCOPE.relative_to(ROOT)), 'sha256': sha(SCOPE)},
    'plan': {'path': str(plan_path.relative_to(ROOT)), 'sha256': sha(plan_path)},
    'preparation_script_sha256': sha(Path(__file__)),
    'parent_map_sha256': PARENT_SHA,
    'new_proof_count': 1, 'previous_source_hashes_rechecked': len(nodes),
    'conservative_source_node_count': len(nodes) + 1,
    'compiler_executed': False, 'HOL_executed': False,
    'proof_acceptance': False, 'full_port_complete': False,
    'independent_review_complete': False,
}
write_new(HERE / 'manifest.json', manifest)
print(json.dumps({'source_sha256': sha(SOURCE), 'plan_sha256': sha(plan_path),
                  'manifest_sha256': sha(HERE / 'manifest.json'), 'source_nodes': len(nodes) + 1}))
