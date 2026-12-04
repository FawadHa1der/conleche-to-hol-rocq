#!/usr/bin/env python3
"""Additive source contract/map checks only; never invoke HOL or a compiler."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[4]
HERE = Path(__file__).resolve().parent
SOURCE = ROOT / 'hol-light/source_fitted_tag_recursor_representative.ml'
SCOPE = ROOT / 'verification/cloud/HOL_GRAPHREC_TAG_RETURN_SOURCE_SCOPE_V1.md'
STATEMENT = ROOT / 'verification/cloud/hol-graphrec-tag-return-statement-v1.txt'
PROPOSAL = ROOT / 'verification/cloud/hol-graphrec-tag-return-proposal-v1.json'
DESIGN_REVIEW = ROOT / 'verification/cloud/hol-graphrec-tag-return-root-design-review-v1.json'
PARENT = ROOT / 'verification/cloud/hol-graphrec-stored-return-source-plan-v1.json'
PARENT_SHA = '9a75d36c70babe7517c186762da0034750897f40cb29e3b40fd6beb3940377bf'
SOURCE_SHA = '00237f249182193844a34a6632356d3f459e2aeb9b7ade82a4d6d2265a34f1f3'
UNIT = 'Source_fitted_tag_recursor_representative'
EXPORT = 'SOURCE_FITTED_TAG_RECURSOR_REPRESENTATIVE'
OPENS = ['Con_leche', 'Checker_foundation', 'Source_union_rec', 'Source_class_union',
         'Source_fitted_class_union', 'Source_generated_call_callee',
         'Source_generated_stored_maps', 'Source_recursor_stored_return',
         'Source_hole_spines', 'Source_hole_telescope', 'Source_recursor_value',
         'Source_graph_recursor_value']
OWNERS = {
    'SET_THEORY': 'Checker_foundation',
    'SOURCE_CALL_RECURSOR_CLASS': 'Source_generated_call_callee',
    'SOURCE_CLASS_CARRIER': 'Source_class_union',
    'SOURCE_CLASS_POINT': 'Source_class_union',
    'SOURCE_CLASS_UNION_VALUES': 'Source_class_union',
    'SOURCE_FITTED_CLASS_UNION_MEM': 'Source_fitted_class_union',
    'SOURCE_GRAPH_RECURSOR_VALUE_APP': 'Source_graph_recursor_value',
    'SOURCE_READ_FIELDS_LENGTH': 'Source_hole_telescope',
    'SOURCE_RECURSOR_FIELDS': 'Source_recursor_value',
    'SOURCE_SPINE_FIT_LENGTH': 'Source_hole_spines',
    'SOURCE_STORED_CLASS_LEVELS': 'Source_generated_stored_maps',
    'SOURCE_STORED_CLASS_MAJOR': 'Source_generated_stored_maps',
    'SOURCE_STORED_CLASS_PARAMS': 'Source_generated_stored_maps',
    'SOURCE_STORED_RECURSOR_INPUT_RETURN': 'Source_recursor_stored_return',
    'SOURCE_UNION_TAGGED_INJ': 'Source_union_rec',
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def write_new(path, value):
    with path.open('x') as stream:
        stream.write(json.dumps(value, indent=2) + '\n')


def verify_source(text, proposed_text):
    """Lexical contract checks, expressly not ML/HOL parsing or proof checking."""
    proposed = proposed_text.split('`', 1)[1].rsplit('`', 1)[0]
    matches = re.findall(r'let\s+(\w+)\s*=\s*prove\s*\(\s*`([^`]*)`\s*,', text)
    require(matches == [(EXPORT, proposed)], 'exact sole theorem statement changed')
    require(not re.search(r'\b(new_axiom|new_definition|new_recursive_definition|mk_thm|CHEAT_TAC)\b', text),
            'unreviewed axiom/definition/escape token')
    opens = re.findall(r'^open (\w+);;', text, re.M)
    require(opens == OPENS, 'explicit namespace changed')
    body = text.split('`,', 1)[1]
    references = set(re.findall(r'\b(?:SOURCE_[A-Z0-9_]+|SET_THEORY)\b', body)) - {EXPORT}
    require(references == set(OWNERS), 'non-core proof reference set changed')
    require(set(OWNERS.values()) <= set(opens), 'proof value owner not explicitly opened')
    rows = re.findall(r'"(SOURCE_[A-Z0-9_]+)",\s*(SOURCE_[A-Z0-9_]+)', body)
    require(rows == [(EXPORT, EXPORT)], 'exact singleton export array changed')
    require('hyp th<>[] || frees(concl th)<>[]' in body, 'closed-export guard missing')
    return {'statement_sha256': hashlib.sha256(proposed.encode()).hexdigest(),
            'explicit_opens': opens, 'non_core_proof_references': sorted(references)}


def verify_order(parent, node):
    order = parent['conservative_topological_order_not_launch_order'] + [node['unit']]
    require(len(order) == len(set(order)), 'duplicate unit in conservative order')
    require(len(parent['units']) + 1 == len(order), 'order does not cover the source rows')
    index = {unit: i for i, unit in enumerate(order)}
    baseline = set(parent['historical_reference_baseline_units'])
    for row in parent['units'] + [node]:
        require(row['unit'] in index, 'source row absent from order')
        for dep in row['conservative_dependencies']:
            require(dep in baseline or dep in index and index[dep] < index[row['unit']],
                    'unknown or later dependency: ' + dep)
    return order


def main():
    require(sha(PARENT) == PARENT_SHA, 'frozen parent map changed')
    require(sha(SOURCE) == SOURCE_SHA, 'frozen new source changed')
    require(sha(PROPOSAL) == 'cf930ccede253f8576b2b9afdb56af3319e98e6342a9351936af4b84b4bf4f51',
            'proposal changed')
    require(sha(DESIGN_REVIEW) == '285c41e5187181cb10ae3859d26cc70459712cc94e61ff616c6fe37bf5a7fe56',
            'root design review changed')
    parent = json.loads(PARENT.read_text())
    require(len(parent['units']) == 2159, 'wrong source parent')
    for row in parent['units']:
        require(sha(ROOT / row['source']) == row['source_sha256'], 'preserved source changed: ' + row['unit'])
    reviewed = json.loads(DESIGN_REVIEW.read_text())['verified_input_sha256']
    for path, digest in reviewed.items():
        require(sha(Path(path)) == digest, 'proposal-bound source changed: ' + path)
    contract = verify_source(SOURCE.read_text(), STATEMENT.read_text())
    owners = []
    for value, module in OWNERS.items():
        path = ROOT / 'hol-light' / (module[0].lower() + module[1:] + '.ml')
        require(re.search(r'let\s+' + value + r'\s*=', path.read_text()) is not None,
                'referenced value missing from explicit owner: ' + value)
        owners.append({'value': value, 'owner': module, 'source': str(path.relative_to(ROOT)),
                       'source_sha256': sha(path)})
    row = {
        'unit': UNIT, 'source': str(SOURCE.relative_to(ROOT)), 'source_sha256': sha(SOURCE),
        'kind': 'new_source_only_fitted_tag_representative_and_value_composition',
        'explicit_source_opens_in_order': OPENS, 'conservative_dependencies': OPENS,
        'recorded_additional_compile_opens': None,
        'full_compile_namespace_reconstructed': False,
        'actual_object_dependencies_available': False,
        'compiled_or_kernel_accepted_by_this_map': False,
    }
    order = verify_order(parent, row)
    plan = {
        'status': 'source_only_conservative_map_not_executable_or_accepted',
        'full_port_complete': False, 'proof_acceptance': False,
        'compiler_executed': False, 'HOL_executed': False, 'proof_lock_acquired': False,
        'actual_native_evidence_read': False, 'execution_authorization': False,
        'new_mathematical_source_authored': True,
        'parent_map': str(PARENT.relative_to(ROOT)), 'parent_map_sha256': PARENT_SHA,
        'parent_rows_byte_value_preserved': True, 'parent_source_hashes_rechecked': len(parent['units']),
        'targets': parent['targets'] + [UNIT], 'local_new_exports': [EXPORT],
        'historical_reference_baseline_units': parent['historical_reference_baseline_units'],
        'reference_baseline_is_fresh_acceptance': False,
        'source_node_count': len(order), 'conservative_topological_order_not_launch_order': order,
        'units': parent['units'] + [row], 'unknown_dependency_nodes': [],
        'runtime_budget': None, 'compile_commands': None,
        'scope': {'path': str(SCOPE.relative_to(ROOT)), 'sha256': sha(SCOPE)},
        'contract': contract, 'non_core_proof_value_owners': owners,
        'proposal_bound_inputs_rechecked': reviewed,
        'root_design_review': {'path': str(DESIGN_REVIEW.relative_to(ROOT)), 'sha256': sha(DESIGN_REVIEW)},
        'unchanged_predecessor_namespace_obligations': {
            'unit': 'Source_recursor_stored_return',
            'source_sha256': '5f35c2fed78eb9b97940f555a5ab8883d7b751dafbd69631c3fbf01eea644c2a',
            'additional_value_owner_modules': ['Source_hole_spines', 'Source_hole_telescope', 'Source_context'],
            'recorded_prior_review': 'verification/cloud/hol-graphrec-stored-return-independent-source-review-v1.json',
            'source_or_prior_plan_repaired': False,
        },
        'remaining_obligations': [
            'ML/HOL parsing, tactics, full compile namespace and actual object closure remain unexecuted.',
            'Frozen stored-return predecessor still needs its own explicit compile namespace reconstruction.',
            'Selected actual-pass witnesses must discharge the explicit model/generated/former metadata.',
            'No whole unrestricted-domain equality, decoding/predecessor transport or five-law kit is established.',
            'Installed-recursion and declaration/history-fold endpoint correspondences remain open.',
            'Fresh serial compilation, exact closed-export and axiom/state audits are required before proof acceptance.',
        ],
    }
    output = ROOT / 'verification/cloud/hol-graphrec-tag-return-source-plan-v1.json'
    write_new(output, plan)
    preserved = []
    for path in [SOURCE, SCOPE, STATEMENT, PROPOSAL, DESIGN_REVIEW, PARENT]:
        target = HERE / path.name
        with target.open('xb') as stream:
            stream.write(path.read_bytes())
        preserved.append({'path': str(path.relative_to(ROOT)), 'sha256': sha(path),
                          'frozen_copy': str(target.relative_to(ROOT)), 'copy_sha256': sha(target)})
    manifest = {
        'status': 'frozen_source_preparation_only_not_proof_acceptance',
        'source': {'path': str(SOURCE.relative_to(ROOT)), 'sha256': sha(SOURCE)},
        'plan': {'path': str(output.relative_to(ROOT)), 'sha256': sha(output)},
        'preparation_script_sha256': sha(Path(__file__)), 'preserved_files': preserved,
        'new_theorem_candidates': 1, 'source_node_count': len(order),
        'old_source_hashes_rechecked': len(parent['units']), 'proposal_bound_paths_rechecked': len(reviewed),
        'explicit_proof_value_owner_count': len(owners), 'statement_exactly_preserved': True,
        'compiler_executed': False, 'HOL_executed': False, 'proof_lock_acquired': False,
        'actual_native_evidence_read': False, 'proof_acceptance': False, 'full_port_complete': False,
        'execution_authorization': False, 'independent_source_review_complete': False,
    }
    write_new(HERE / 'manifest.json', manifest)
    print(json.dumps({'source_sha256': sha(SOURCE), 'plan_sha256': sha(output),
                      'manifest_sha256': sha(HERE / 'manifest.json'), 'source_nodes': len(order)}))


if __name__ == '__main__':
    main()
