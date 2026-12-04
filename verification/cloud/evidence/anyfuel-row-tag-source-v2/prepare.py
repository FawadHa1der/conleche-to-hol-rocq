#!/usr/bin/env python3
"""Pure source and additive-map checks; never run proof tools or acquire locks."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[4]
HERE = Path(__file__).resolve().parent
SOURCE = ROOT / 'hol-light/source_anyfuel_container_history_row_tag_representative.ml'
STATEMENT = ROOT / 'verification/cloud/hol-anyfuel-row-tag-representative-statement-v1.txt'
DESIGN = ROOT / 'verification/cloud/HOL_ANYFUEL_PREMISE_AUDIT_AND_ROW_TAG_PROPOSAL_V1.md'
SCOPE = ROOT / 'verification/cloud/HOL_ANYFUEL_ROW_TAG_SOURCE_SCOPE_V2.md'
REVIEW = ROOT / 'verification/cloud/hol-anyfuel-row-tag-root-statement-review-v1.json'
PARENT = ROOT / 'verification/cloud/hol-graphrec-tag-return-source-plan-v1.json'
PARENT_SHA = '69bc98b5128bc6f75b73c71c7e608ad74d3789f627901fa9724b5ad216053255'
SOURCE_SHA = '8b3b9458837b38a2c08201d2a0e4e596fec527b04896231feb321ae79eb9eda2'
REVIEW_SHA = 'd945d4fa2272a8690e965012b1bd92ea93a2970230566512025b2f6a70676637'
TERM_SHA = '3db367e86684ebc8521a31d43513f6890455300291e17a61dcac3bc7a229c1c3'
UNIT = 'Source_anyfuel_container_history_row_tag_representative'
EXPORT = 'SOURCE_ANYFUEL_CONTAINER_HISTORY_ROW_TAG_REPRESENTATIVE'
OPENS = [
    'Con_leche', 'Graded_kernel', 'Source_anyfuel_container_history_services',
    'Source_container_history_state', 'Source_context', 'Source_constants', 'Source_syntax',
    'Source_declaration_checks', 'Source_rec_typecheck', 'Source_rec_selected_assignment',
    'Source_selected_motive_run', 'Source_anyfuel_container_callee_metadata',
    'Source_container_lfp_state', 'Source_container_executed_call_member',
    'Source_container_call_records', 'Source_stored_lfp_state',
    'Source_fitted_tag_recursor_representative', 'Source_graph_rec_assignment',
]
OWNERS = {
    'GEM_LEGACY': 'Graded_kernel',
    'SOURCE_ANYFUEL_CONTAINER_HISTORY_STATE_CORE': 'Source_anyfuel_container_history_services',
    'SOURCE_ANYFUEL_CONTAINER_SELECTED_CALLEE_METADATA': 'Source_anyfuel_container_callee_metadata',
    'SOURCE_CHECK_CONSTANT_SCOPE': 'Source_declaration_checks',
    'SOURCE_CLASS_CONST_ACCEPTANCE': 'Source_rec_typecheck',
    'SOURCE_CLASS_CONST_TYPE': 'Source_rec_typecheck',
    'SOURCE_CLOSED_WITH_PARAMS': 'Source_constants', 'SOURCE_CLOSE_NO_FVARS': 'Source_syntax',
    'SOURCE_CONTAINER_CLASS_CALL_RECORD': 'Source_container_call_records',
    'SOURCE_CONTAINER_EXECUTED_CALL_MEMBER': 'Source_container_executed_call_member',
    'SOURCE_CONTAINER_HISTORY_STATE': 'Source_container_history_state',
    'SOURCE_FITTED_TAG_RECURSOR_REPRESENTATIVE': 'Source_fitted_tag_recursor_representative',
    'SOURCE_GRADEDTY': 'Source_context', 'SOURCE_GRAPH_REC_ASSIGNMENT': 'Source_graph_rec_assignment',
    'SOURCE_LFP_CONTAINER_SUPPORTED_RECORDS': 'Source_container_lfp_state',
    'SOURCE_LFP_FORMER_RECORD': 'Source_stored_lfp_state',
    'SOURCE_PASS_SELECTED_MOTIVE': 'Source_selected_motive_run', 'SOURCE_READ_AT': 'Source_syntax',
    'SOURCE_STORED_REC_GENERATED_SIGNATURE': 'Source_rec_selected_assignment',
}
HELPERS = [
    ('SOURCE_STORED_REC_GENERATED_SIGNATURE', [
        'source_pureKnot mode anyFuel', 'env:kenv', 'envR:kenv', 'g:source_class_gen',
        'source_blockK(source_passShape q)', 'source_bs_recs(source_passShape q)',
        'incoming:constant_val list', 'source_readClasses(source_passReading q)',
        'gens:constant_val list', 'recOf:num->kname option',
        'rows:(constant_val#source_target_major#kexpr list)list', 'j:num',
        'row:constant_val#source_target_major#kexpr list']),
    ('SOURCE_ANYFUEL_CONTAINER_SELECTED_CALLEE_METADATA', [
        'S:st_ops', 'priorval:kname->(kname->num)->V', 'priorBlocks:source_lfp_datum list',
        'cval:kname->(kname->num)->V', 'env:kenv', 'blocks:source_lfp_datum list',
        'current:source_lfp_datum', 'mode:source_mode', 'anyFuel:num', 'fe:source_full_env',
        'p:source_block_shape', 'isRec:bool', 'q:source_block_pass', 'tys:kexpr list',
        'g:source_class_gen', 'c:num', 'np:num']),
    ('SOURCE_CONTAINER_EXECUTED_CALL_MEMBER', [
        'S:st_ops', 'priorval:kname->(kname->num)->V', 'priorBlocks:source_lfp_datum list',
        'cval:kname->(kname->num)->V', 'env:kenv', 'blocks:source_lfp_datum list',
        'current:source_lfp_datum', 'source_pureKnot mode anyFuel', 'fe:source_full_env',
        'p:source_block_shape', 'isRec:bool', 'q:source_block_pass', 'tys:kexpr list',
        'g:source_class_gen', 'c:num', 'np:num']),
    ('SOURCE_CONTAINER_CLASS_CALL_RECORD', [
        'S:st_ops', 'cval:kname->(kname->num)->V', 'env:kenv', 'blocks:source_lfp_datum list',
        'g:source_class_gen', 'source_passReading q', 'c:num', 'cv:constant_val', 'caps:ind_caps']),
    ('SOURCE_FITTED_TAG_RECURSOR_REPRESENTATIVE', [
        'S:st_ops', 'cval:kname->(kname->num)->V', 'env:kenv', 'blocks:source_lfp_datum list',
        'phi:kname->num', '\\i:num. st_empty S', 'g:source_class_gen', 'source_passReading q',
        'c:num', 'slot:num', 'fvs:kexpr list', 'major:kexpr',
        'cv_type(FST(row:constant_val#source_target_major#kexpr list))',
        'prefix:V list', 'cv:constant_val', 'caps:ind_caps', 'i:V', 'v:V']),
]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def write_new(path, value):
    with path.open('x') as stream:
        stream.write(json.dumps(value, indent=2) + '\n')


def verify_source(text, proposed_text):
    """Lexical checks only, not an ML/HOL parser or proof validator."""
    proposed = proposed_text.split('`', 1)[1].rsplit('`', 1)[0]
    require(hashlib.sha256(proposed.encode()).hexdigest() == TERM_SHA, 'approved proposed term changed')
    matches = re.findall(r'let\s+(\w+)\s*=\s*prove\s*\(\s*`([^`]*)`\s*,', text)
    require(matches == [(EXPORT, proposed)], 'exact sole theorem statement changed')
    require(not re.search(r'\b(new_axiom|new_definition|new_recursive_definition|mk_thm|CHEAT_TAC|ASSUME)\b', text),
            'unreviewed axiom/definition/bare-assumption token')
    opens = re.findall(r'^open (\w+);;', text, re.M)
    require(opens == OPENS, 'explicit namespace changed')
    body = text.split('`,', 1)[1]
    references = set(re.findall(r'\b(?:SOURCE_[A-Z0-9_]+|GEM_LEGACY)\b', body)) - {EXPORT}
    require(references == set(OWNERS), 'non-core proof reference set changed')
    require(set(OWNERS.values()) <= set(opens), 'proof owner not explicitly opened')
    calls = [(name, re.findall(r'`([^`]+)`', args)) for args, name in
             re.findall(r'MP_TAC\(SPECL\[(.*?)\]\s*(SOURCE_[A-Z0-9_]+)\)', body, re.S)]
    require(calls == HELPERS, 'explicit helper arguments/order changed')
    exports = re.findall(r'"(SOURCE_[A-Z0-9_]+)",\s*(SOURCE_[A-Z0-9_]+)', body)
    require(exports == [(EXPORT, EXPORT)], 'singleton export array changed')
    require('hyp th<>[] || frees(concl th)<>[]' in body, 'closed-export guard missing')
    require(body.count('X_CHOOSE_THEN `cv:constant_val`') == 1 and
            body.count('X_CHOOSE_THEN `caps:ind_caps`') == 1, 'selected former witnesses changed')
    require('UNDISCH_TAC `source_getDefault(source_readClasses(source_passReading q))j 0=c`' in body,
            'exact row class normalization missing')
    return {'quoted_term_sha256': TERM_SHA, 'explicit_opens': opens,
            'non_core_proof_references': sorted(references),
            'explicit_helper_specializations': [{'theorem': name, 'argument_count': len(args),
                                                  'arguments_in_order': args} for name, args in calls]}


def closure_order(target, known, dependencies):
    """Conservative project-source order, rejecting unknown nodes and cycles."""
    order, active, done = [], [], set()
    def visit(unit):
        if unit in known or unit in done:
            return
        require(unit not in active, 'dependency cycle: ' + unit)
        require(unit in dependencies, 'unknown prerequisite: ' + unit)
        active.append(unit)
        for dep in dependencies[unit]:
            visit(dep)
        active.pop()
        done.add(unit)
        order.append(unit)
    visit(target)
    return order


def verify_extension_order(parent, additions):
    order = parent['conservative_topological_order_not_launch_order'] + [node['unit'] for node in additions]
    require(len(order) == len(set(order)), 'duplicate unit in conservative order')
    require(len(parent['units']) + len(additions) == len(order), 'source/order count mismatch')
    index = {name: i for i, name in enumerate(order)}
    baseline = set(parent['historical_reference_baseline_units'])
    for row in parent['units'] + additions:
        require(row['unit'] in index, 'source absent from order')
        for dep in row['conservative_dependencies']:
            require(dep in baseline or dep in index and index[dep] < index[row['unit']],
                    'unknown or later dependency: ' + dep)
    return order


def verify_order(parent, node):
    return verify_extension_order(parent, [node])


def collect_additions(parent, target):
    known = {row['unit'] for row in parent['units']} | set(parent['historical_reference_baseline_units'])
    index = {path.stem[0].upper() + path.stem[1:]: path for path in (ROOT / 'hol-light').glob('*.ml')}
    dependencies, rows = {}, {}
    def inspect(unit):
        if unit in known or unit in dependencies:
            return
        require(unit in index, 'unknown prerequisite source: ' + unit)
        path = index[unit]
        text = path.read_text()
        opens = re.findall(r'^open (\w+);;', text, re.M)
        qualified = sorted(set(re.findall(r'\b([A-Z][A-Za-z0-9_]*)\.[A-Za-z_]', text)) & set(index))
        deps = list(dict.fromkeys(opens + qualified))
        dependencies[unit] = deps
        rows[unit] = {
            'unit': unit, 'source': str(path.relative_to(ROOT)), 'source_sha256': sha(path),
            'kind': 'new_source_only_same_row_reverse_fitted_domain_and_assignment' if unit == target else
                    'unchanged_prerequisite_source_new_to_this_conservative_map',
            'mathematical_source_authored_by_this_extension': unit == target,
            'explicit_source_opens_in_order': opens, 'qualified_project_module_references': qualified,
            'conservative_dependencies': deps, 'recorded_additional_compile_opens': None,
            'full_compile_namespace_reconstructed': False, 'actual_object_dependencies_available': False,
            'compiled_or_kernel_accepted_by_this_map': False,
        }
        for dep in deps:
            inspect(dep)
    inspect(target)
    return [rows[unit] for unit in closure_order(target, known, dependencies)]


def main():
    require(sha(PARENT) == PARENT_SHA, 'parent map changed')
    require(sha(SOURCE) == SOURCE_SHA, 'frozen candidate changed')
    require(sha(REVIEW) == REVIEW_SHA, 'root statement review changed')
    parent = json.loads(PARENT.read_text())
    require(len(parent['units']) == 2160, 'wrong parent source count')
    for row in parent['units']:
        require(sha(ROOT / row['source']) == row['source_sha256'], 'old source changed: ' + row['unit'])
    reviewed = json.loads(REVIEW.read_text())['verified_inputs']
    for name, record in reviewed.items():
        path = Path(name)
        require(str(path.resolve()) == record['resolved_path'] and sha(path) == record['sha256'],
                'root-reviewed source changed: ' + name)
    contract = verify_source(SOURCE.read_text(), STATEMENT.read_text())
    owners = []
    for value, module in OWNERS.items():
        path = ROOT / 'hol-light' / (module[0].lower() + module[1:] + '.ml')
        require(re.search(r'let\s+' + value + r'\s*=', path.read_text()) is not None,
                'proof value missing from explicit owner: ' + value)
        owners.append({'value': value, 'owner': module, 'path': str(path.relative_to(ROOT)), 'sha256': sha(path)})
    additions = collect_additions(parent, UNIT)
    require(additions[-1]['unit'] == UNIT, 'target not last in additive closure')
    require(additions[-1]['explicit_source_opens_in_order'] == OPENS, 'target namespace drift')
    require(len(additions) == 11, 'unexpected additive closure size')
    order = verify_extension_order(parent, additions)
    plan = {
        'status': 'source_only_conservative_map_not_executable_or_accepted',
        'full_port_complete': False, 'proof_acceptance': False, 'execution_authorization': False,
        'compiler_executed': False, 'HOL_executed': False, 'proof_lock_acquired': False,
        'actual_build_or_acceptance_evidence_read': False, 'new_mathematical_source_authored': True,
        'parent_map': str(PARENT.relative_to(ROOT)), 'parent_map_sha256': PARENT_SHA,
        'parent_rows_byte_value_preserved': True, 'parent_source_hashes_rechecked': len(parent['units']),
        'targets': parent['targets'] + [UNIT], 'local_new_exports': [EXPORT],
        'historical_reference_baseline_units': parent['historical_reference_baseline_units'],
        'reference_baseline_is_fresh_acceptance': False,
        'source_node_count': len(order), 'conservative_topological_order_not_launch_order': order,
        'units': parent['units'] + additions, 'unknown_dependency_nodes': [],
        'added_source_nodes': [row['unit'] for row in additions],
        'added_unchanged_prerequisite_count': len(additions) - 1,
        'new_mathematical_sources_authored': 1,
        'closure_method': 'Recursively preserve explicit source opens in order, then sorted qualified project-module references; inherited baseline remains historical; unqualified/compiler namespaces are not reconstructed.',
        'runtime_budget': None, 'compile_commands': None, 'contract': contract,
        'scope': {'path': str(SCOPE.relative_to(ROOT)), 'sha256': sha(SCOPE)},
        'non_core_proof_value_owners': owners, 'root_reviewed_paths_rechecked': reviewed,
        'root_statement_review': {'path': str(REVIEW.relative_to(ROOT)), 'sha256': REVIEW_SHA},
        'unchanged_predecessor_namespace_obligations': parent['unchanged_predecessor_namespace_obligations'],
        'remaining_obligations': [
            'New theorem and both local predecessor candidates have not been compiled or kernel accepted.',
            'Frozen stored-return additional compile opens remain unresolved by these source opens.',
            'Reconstruct actual full namespace, object interfaces and dependency closure before an executable recipe.',
            'Actual-pass caller must use its same recorded values/environment, datum, g, type/rule loops and j,row.',
            'Broad anyfuel kit/declaration/history drafts are preserved, not replaced or newly accepted.',
            'Whole-domain, all-fields, installed-equation and source-to-x64 correspondences remain open.',
        ],
    }
    target = ROOT / 'verification/cloud/hol-anyfuel-row-tag-source-plan-v2.json'
    write_new(target, plan)
    copies = []
    for path in [SOURCE, STATEMENT, DESIGN, SCOPE, REVIEW, PARENT]:
        out = HERE / path.name
        with out.open('xb') as stream:
            stream.write(path.read_bytes())
        copies.append({'path': str(path.relative_to(ROOT)), 'sha256': sha(path),
                       'frozen_copy': str(out.relative_to(ROOT)), 'copy_sha256': sha(out)})
    manifest = {
        'status': 'frozen_source_preparation_only_not_proof_acceptance',
        'source': {'path': str(SOURCE.relative_to(ROOT)), 'sha256': sha(SOURCE)},
        'plan': {'path': str(target.relative_to(ROOT)), 'sha256': sha(target)},
        'preparation_script_sha256': sha(Path(__file__)), 'preserved_files': copies,
        'old_source_hashes_rechecked': len(parent['units']), 'root_bound_paths_rechecked': len(reviewed),
        'source_node_count': len(order), 'new_theorem_candidates': 1,
        'added_source_nodes': len(additions), 'added_unchanged_prerequisite_count': len(additions) - 1,
        'failed_single_row_preflight_preserved': 'verification/cloud/evidence/anyfuel-row-tag-source-v1/failure.json',
        'explicit_proof_owner_count': len(owners), 'helper_specializations_checked': len(HELPERS),
        'statement_exactly_preserved': True,
        'compiler_executed': False, 'HOL_executed': False, 'proof_lock_acquired': False,
        'actual_build_or_acceptance_evidence_read': False, 'proof_acceptance': False,
        'full_port_complete': False, 'execution_authorization': False,
        'independent_source_review_complete': False,
    }
    write_new(HERE / 'manifest.json', manifest)
    print(json.dumps({'source_sha256': sha(SOURCE), 'plan_sha256': sha(target),
                      'manifest_sha256': sha(HERE / 'manifest.json'), 'source_nodes': len(order)}))


if __name__ == '__main__':
    main()
