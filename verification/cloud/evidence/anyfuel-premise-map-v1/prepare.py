#!/usr/bin/env python3
"""Read source only and write a pinned premise/call-site design map once."""
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parents[4]
HERE = Path(__file__).resolve().parent


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def pin(relative):
    path = ROOT / relative
    return {'path': relative, 'sha256': sha(path)}


def symbol(path, name):
    text = (ROOT / path).read_text()
    lines = [i for i, line in enumerate(text.splitlines(), 1) if name in line]
    if not lines:
        raise ValueError('missing source symbol: ' + name)
    return {'path': path, 'sha256': sha(ROOT / path), 'symbol': name, 'occurrence_lines': lines}


def edge(caller, producer, name, classification, witness):
    return {'caller': symbol('hol-light/' + caller + '.ml', name),
            'producer': symbol('hol-light/' + producer + '.ml', name),
            'premise_classification': classification, 'same_witness_requirement': witness,
            'acceptance_status': 'source_call_inspected_no_kernel_replay_by_this_audit'}


def main():
    peer_path = 'verification/cloud/hol-anyfuel-literal-premise-peer-map-v1.json'
    peer = json.loads((ROOT / peer_path).read_text())
    proposal_peer_path = 'verification/cloud/hol-anyfuel-row-tag-proposal-peer-review-v1.json'
    proposal_peer = json.loads((ROOT / proposal_peer_path).read_text())
    pins = dict(peer['input_sha256'])
    pins.update(proposal_peer['source_sha256'])
    for name in ['source_lambda', 'source_knot', 'source_container_static_state',
                 'source_container_history_installed_state', 'source_container_lfp_state',
                 'source_checked_recursor_signature', 'source_stored_rec_graph_value',
                 'source_generated_types', 'source_container_executed_call_member',
                 'source_container_call_records', 'source_rec_selected_assignment',
                 'source_graph_rec_assignment', 'source_fitted_tag_recursor_representative']:
        path = 'hol-light/' + name + '.ml'
        pins[path] = sha(ROOT / path)
    edges = [
        edge('source_anyfuel_fitted_actual_pass_graph_induction_from_inputs_exact',
             'source_anyfuel_fitted_actual_pass_graph_inputs_exact',
             'SOURCE_ANYFUEL_ACTUAL_PASS_GRAPH_STATIC_INPUTS_EXACT',
             'actual pass and incoming history produce the concrete static package, not a supplied fifth law',
             'preserve ctx,hs,outs,st,g,stream,gens and exact recorded readings'),
        edge('source_anyfuel_container_history_actual_graph_kit_from_inputs_exact',
             'source_anyfuel_fitted_actual_pass_graph_induction_from_inputs_exact',
             'SOURCE_ANYFUEL_ACTUAL_PASS_GRAPH_INDUCTION_FROM_INPUTS_EXACT',
             'fifth law is a conclusion; fitting prefix remains the local domain parameter',
             'the seven extracted witnesses are reused unchanged'),
        edge('source_anyfuel_container_history_actual_graph_kit_from_inputs_exact',
             'source_anyfuel_container_history_graph_laws',
             'SOURCE_ANYFUEL_CONTAINER_HISTORY_GRAPH_RECURSOR_LAWS',
             'remaining four kit laws consume current pass/record facts and good/fitting prefix',
             'same generated g, recorded constructor cval/env, blocks, prefix and anyFuel'),
        edge('source_anyfuel_container_history_actual_recursor_state_literal',
             'source_anyfuel_container_history_actual_graph_kit_from_inputs_exact',
             'SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_GRAPH_KIT_FROM_INPUTS_EXACT',
             'the actual kit is derived and named actual_prefix_kit, not assumed',
             'same seven witnesses; specialize baseRho to the empty valuation'),
        edge('source_anyfuel_container_history_actual_recursor_state_literal',
             'source_anyfuel_container_history_generated_installed_exact',
             'SOURCE_ANYFUEL_CONTAINER_GENERATED_INSTALLED_STATE_EXACT',
             'callee has a conditional kit premise; caller supplies its just-derived kit',
             'rows=generated, incoming=stream, exact current recorded datum/readings and constructor env'),
        edge('source_anyfuel_container_history_actual_recursor_state_literal',
             'source_anyfuel_container_history_pass_checking_transfer_exact',
             'SOURCE_ANYFUEL_CONTAINER_PASS_CHECKING_TRANSFER_EXACT',
             'checking-model transfer is derived from the same accepted pass, not a final-state premise',
             'same ctx,hs,outs,st, former readings, constructor readings and anyFuel'),
        edge('source_anyfuel_container_history_actual_block_tail_literal',
             'source_anyfuel_container_history_actual_recursor_state_literal',
             'SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_RECURSOR_STATE_LITERAL',
             'literal recursor installation produces final model/transfer used by block-table tail',
             'genRecCheck is extracted from this very block-tail success'),
        edge('source_anyfuel_full_inductive_literal',
             'source_anyfuel_container_history_actual_block_tail_literal',
             'SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_BLOCK_LITERAL',
             'non-pinned inductive branch consumes its current successful fuel and prior/after prefix provenance',
             'after prefix is derived by appending this declaration to the same run'),
        edge('source_anyfuel_full_declaration_literal', 'source_anyfuel_full_inductive_literal',
             'SOURCE_ANYFUEL_FULL_INDUCTIVE_LITERAL',
             'one of seven declaration cases; incoming installed history is the step invariant',
             'same current mode,fuel,fe,out,decl and previous declaration list'),
        edge('source_anyfuel_history_run_literal', 'source_anyfuel_full_declaration_literal',
             'SOURCE_ANYFUEL_FULL_DECLARATION_LITERAL',
             'history induction derives each successor state from its own successful current fuel',
             'the prefix is extended with the same head declaration and intermediate environment'),
        edge('source_anyfuel_history_run_literal', 'source_anyfuel_history_run_literal',
             'SOURCE_ANYFUEL_HISTORY_RUN_EXTENSION_LITERAL',
             'whole run starts from the empty installed state; no final-history endpoint premise',
             'same mode,pins,ds,out; no common fuel is chosen'),
        edge('source_anyfuel_initial', 'source_anyfuel_history_run',
             'SOURCE_ANYFUEL_HISTORY_RUN',
             'older same-statement anyfuel history already has downstream semantic consumers',
             'literal repair still needs a reviewed executable source-selection route; no duplicate endpoint needed'),
        edge('source_anyfuel_split_history', 'source_anyfuel_history_run',
             'SOURCE_ANYFUEL_HISTORY_RUN',
             'existing split-history composition already connects fueled refinement to installed history',
             'do not relabel source existence or old runtime references as current acceptance'),
    ]
    for e in edges:
        for side in ['caller', 'producer']:
            pins[e[side]['path']] = e[side]['sha256']
    checked_pins = {}
    for relative, digest in sorted(pins.items()):
        path = Path(relative) if Path(relative).is_absolute() else ROOT / relative
        if sha(path) != digest:
            raise ValueError('input changed: ' + relative)
        checked_pins[relative] = digest
    statement = 'verification/cloud/hol-anyfuel-row-tag-representative-statement-v1.txt'
    design = 'verification/cloud/HOL_ANYFUEL_PREMISE_AUDIT_AND_ROW_TAG_PROPOSAL_V1.md'
    metadata = [
        {'generic_premise': 'generated major/type and selected class at exact row j',
         'source': symbol('hol-light/source_rec_selected_assignment.ml', 'SOURCE_STORED_REC_GENERATED_SIGNATURE'),
         'discharge': 'same accepted type/rule loops plus nthOption rows j; default class and MEM are conclusions'},
        {'generic_premise': 'GradedDenoted at the selected readAt-0 generated signature and EnvModel',
         'source': symbol('hol-light/source_anyfuel_container_history_graph_member.ml', 'SOURCE_CLASS_CONST_TYPE'),
         'discharge': 'existing internal derivation: history core -> callsSound -> checked constant grading; closedness gives readAt-0 identity; no grading callback'},
        {'generic_premise': 'motive slot at the selected class',
         'source': symbol('hol-light/source_anyfuel_container_history_graph_member.ml', 'SOURCE_PASS_SELECTED_MOTIVE'),
         'discharge': 'same block pass, selected MEM class and genSlots=readSlots'},
        {'generic_premise': 'same selected former lookup, level count, index/parameter arities and instantiated former type',
         'source': symbol('hol-light/source_anyfuel_container_callee_metadata.ml', 'SOURCE_ANYFUEL_CONTAINER_SELECTED_CALLEE_METADATA'),
         'discharge': 'actual same-pass normalized classes/former-type run and persistent record state'},
        {'generic_premise': 'former entry/values, selected stored name, retained names and exact cv_lparams equality',
         'source': symbol('hol-light/source_container_call_records.ml', 'SOURCE_CONTAINER_CLASS_CALL_RECORD'),
         'discharge': 'executed-call member plus stored records and the exact Env_find lookup returned above; same cv/caps, not an unrelated existential record'},
        {'generic_premise': 'fitting prefix and original fitted tagged member',
         'source': symbol('hol-light/source_fitted_tag_recursor_representative.ml', 'SOURCE_FITTED_TAG_RECURSOR_REPRESENTATIVE'),
         'discharge': 'remain explicit local inputs; the theorem constructs a representative and full fit, never assumes them'},
        {'generic_premise': 'value belongs to the chosen assignment position j,row',
         'source': symbol('hol-light/source_graph_rec_assignment.ml', 'SOURCE_GRAPH_REC_ASSIGNMENT'),
         'discharge': 'definition uses exact row-derived default class and generated-major equality; every base valuation is empty'},
    ]
    output = {
        'schema': 'hol_anyfuel_premise_callsite_and_row_tag_proposal_v1',
        'status': 'source_premise_audit_and_unimplemented_lemma_proposal',
        'main_finding': 'No absent broad kit/declaration/history endpoint found; missing local reverse-domain-to-same-row-assignment composition identified.',
        'source_input_sha256': checked_pins, 'callsite_premise_map': edges,
        'proposed_theorem': 'SOURCE_ANYFUEL_CONTAINER_HISTORY_ROW_TAG_REPRESENTATIVE',
        'exact_statement': pin(statement), 'design': pin(design),
        'generic_premise_discharge_map': metadata,
        'actual_pass_callsite_substitution': {
            'fe': 'base', 'q': 'actual extracted pass q', 'isRec': 'source_blockRawRec p',
            'priorval': 'incoming priorval', 'priorBlocks': 'incoming blocks',
            'current': 'source_recordedLfpData S priorval(flattenEnv base)ctx source_positiveIndexLevels(passShape q)outs',
            'cval': 'recorded constructor readings built from the SAME recorded former readings,ctx,outs',
            'env': 'source_consBlockCtors(bs_nP(passShape q))(passCtors q)(flattenEnv(passEnv q))',
            'blocks': 'APPEND incomingBlocks[current]', 'tys': 'MAP cv_type(passFormers q)',
            'np': 'source_bs_nP(source_passShape q)', 'g': 'same extracted g',
            'incoming': 'same stream', 'gens': 'same gens', 'rows': 'same generated',
            'recOf': 'source_classRecOf(readClasses(passReading q))gens',
            'envR': 'source_classFeR(passShape q)(genClasses g)gens(readClasses(passReading q))env',
            'anyFuel': 'same successful current anyFuel', 'j,row': 'any exact nthOption generated j=SOME row',
            'prefix,i,v': 'arbitrary fitting prefix and tagged member at its row-derived class',
        },
        'no_extra_kit_endpoint_grading_callback_fuel_bound_or_tuple_injectivity_assumed': True,
        'current_state_assumptions': 'separate historyState, supportedState and shape; no new bundled positive-index coverage premise',
        'fuel_boundary': 'all operational calls use source_pureKnot mode anyFuel; source_core mode=source_pureKnot mode(2 EXP 62) remains a separate specialization',
        'acceptance_boundary': {
            'literal_and_exact_drafts': 'source-only/unreplayed; theorem declarations are not fresh kernel acceptance',
            'historical_fixedfuel_or_old_anyfuel_sources': 'preserved references; no runtime acceptance inferred by this source audit',
            'new_generic_representative': 'root/peer source-reviewed only, not a freshly accepted HOL theorem',
            'actual_build_or_acceptance_evidence_read': False,
        },
        'peer_records': [pin(peer_path), pin(proposal_peer_path)],
        'source_only_root_review': pin('verification/cloud/hol-graphrec-tag-return-root-source-review-v1.json'),
        'preparation_script_sha256': sha(Path(__file__)),
        'implementation_authored': False, 'implementation_authorized': False,
        'compiler_executed': False, 'HOL_executed': False, 'proof_lock_acquired': False,
        'proof_acceptance': False, 'full_port_complete': False,
    }
    target = ROOT / 'verification/cloud/hol-anyfuel-premise-callsite-map-v1.json'
    with target.open('x') as stream:
        stream.write(json.dumps(output, indent=2) + '\n')
    print(json.dumps({'map_sha256': sha(target), 'input_paths': len(checked_pins),
                      'statement_sha256': sha(ROOT / statement), 'design_sha256': sha(ROOT / design)}))


if __name__ == '__main__':
    main()
