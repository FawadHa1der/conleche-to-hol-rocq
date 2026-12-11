"""Finite source-only review. Never loads a compiler or reads a failed build."""
from pathlib import Path
import datetime, difflib, hashlib, json

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
E = C / 'evidence'
H = E / 'pool-copy0-body-reduction-repair-source-v1'
OUT = E / 'pool-copy0-body-reduction-independent-source-v1'
FREEZE_SHA = 'bed6fad49f0f8c02e127367d553e7bc7992e2d912d5881698740a3b069503594'
checked = {}
checks = {}

def read(path, expected):
    path = Path(path)
    raw = path.read_bytes()
    assert len(raw) < 65536, str(path)
    assert hashlib.sha256(raw).hexdigest() == expected, str(path)
    checked[str(path)] = expected
    return raw

def check(name, result):
    assert result, name
    checks[name] = True

freeze = json.loads(read(H / 'freeze.json', FREEZE_SHA))
raws = {p: read(p, s) for p, s in {**freeze['files'], **freeze['reference_sources']}.items()}
check('all_author_packet_and_reference_hashes_match', len(raws) == 9)
before = raws[str(H / 'before/AguaLArenaPoolCopy0.v')].decode()
after = raws[str(H / 'after/AguaLArenaPoolCopy0.v')].decode()
agual = raws[str(R / 'rocq/AguaL.v')].decode()
loop = raws[str(R / 'rocq/AguaLArenaPoolCopy0Loop.v')].decode()
old = ' intros Lookup Run;cbn[poolCopy0Body step evalArgs evalE bind]in Run.\n'
new = ''' intros Lookup Run.
 change(bind
   (bind(invoke p(exec p fuel)"pool_alloc0"[locals s 1]s)
    (fun callResult=>let '(values,mid):=callResult in
     Ok(Normal,setLocs mid[2%nat]values)))
   (fun outcome=>let '(outSignal,after):=outcome in
    match outSignal with
    | Normal=>step p(exec p fuel)(Seq copy0Loop(Return[Var 2]))after
    | _=>Ok(outSignal,after)
    end)=Ok(signal,t))in Run.
'''
check('original_tactic_occurs_once', before.count(old) == 1)
check('candidate_exactly_one_span_substitution', before.replace(old, new) == after)
prefix, suffix = before.split(old)
check('entire_prefix_through_first_statement_unchanged', after.startswith(prefix))
check('entire_suffix_after_initial_tactic_unchanged', after.endswith(suffix))
check('both_theorems_and_proof_counts_unchanged', before.count('Theorem ') == after.count('Theorem ') == 2 and before.count('Proof.') == after.count('Proof.') == 2 and before.count('Qed.') == after.count('Qed.') == 2)
check('all_bytes_after_first_Qed_unchanged', before.split('Qed.', 1)[1] == after.split('Qed.', 1)[1])
check('second_theorem_statement_and_proof_unchanged', before.split('Theorem pool_copy0_literal_success', 1)[1] == after.split('Theorem pool_copy0_literal_success', 1)[1])
check('recorded_diff_is_exact', raws[str(H / 'candidate.diff')].decode() == ''.join(difflib.unified_diff(before.splitlines(True), after.splitlines(True), fromfile='before/AguaLArenaPoolCopy0.v', tofile='after/AguaLArenaPoolCopy0.v')))
check('exact_body_is_outer_Seq_Call_tail_Seq', 'Definition poolCopy0Body :=\n Seq(Call[2%nat]"pool_alloc0"[Var 1])(Seq copy0Loop(Return[Var 2])).' in loop)
check('exact_bind_propagates_Error_unchanged', 'Definition bind {A B} (r : result A) (f : A -> result B) :=\n  match r with Ok x=>f x | Error e=>Error e end.' in agual)
check('notation_is_right_associative_bind', 'Notation "x <- a ;; b" := (bind a (fun x => b))\n  (at level 100, a at next level, right associativity).' in agual)
check('exact_Seq_branch_matches_outer_bind', "| Seq a b=>r <- step p k a s ;; let '(r,t):=r in match r with Normal=>step p k b t | _=>Ok (r,t) end" in agual)
check('exact_Call_branch_matches_inner_bind', "| Call xs f args=>vs <- evalArgs args s ;; r <- invoke p k f vs s ;; let '(rs,t):=r in Ok (Normal,setLocs t xs rs)" in agual)
check('Var_evaluation_is_pure_local_read', '| Const w=>Ok w | Var x=>Ok (locals s x)' in agual)
check('singleton_evalArgs_reduces_without_effects', 'Fixpoint evalArgs es s := match es with\n  | []=>Ok [] | e::es=>v <- evalE e s ;; vs <- evalArgs es s ;; Ok (v::vs) end.' in agual)
check('invoke_result_type_and_caller_state_preserved', 'Definition invoke p (k : stmt -> state -> result (signal * state)) f vs s : result (list word * state) :=' in agual and 'invoke p(exec p fuel)"pool_alloc0"[locals s 1]s' in new)
check('two_nested_binds_preserved_without_reassociation', new.count('bind') == 2 and 'change(bind\n   (bind(invoke' in new)
check('Call_result_normal_and_destination_exact', "let '(values,mid):=callResult in\n     Ok(Normal,setLocs mid[2%nat]values)" in new)
check('tail_remains_step_Seq_at_original_fuel', '| Normal=>step p(exec p fuel)(Seq copy0Loop(Return[Var 2]))after' in new)
check('nonnormal_signal_and_state_pass_through', '| _=>Ok(outSignal,after)' in new)
check('equality_RHS_and_hypothesis_remain_exact', new.endswith('end)=Ok(signal,t))in Run.\n'))
check('allocator_destruct_immediately_follows_replacement', suffix.startswith(' destruct(invoke p(exec p fuel)"pool_alloc0"[locals s 1]s)\n   as[[values mid]|error]eqn:Call;cbn[bind]in Run;[|discriminate].'))
check('no_added_assumption_admission_definition_or_opacity', not any(token in new for token in ('Admitted', 'admit', 'Axiom', 'Parameter', 'Hypothesis', 'Definition', 'Fixpoint', 'Opaque', 'Transparent', 'Strategy')))
check('inserted_tactic_does_not_expand_loop_body', 'copy0Body' not in new and 'While' not in new and 'cbn' not in new)
diagnosis = json.loads(raws[str(H / 'diagnosis.json')])
check('author_marks_stalled_tactic_unobserved', diagnosis['exact_stalled_tactic_observed'] is False)
check('author_limits_proof_and_timing_claims', diagnosis['compiler_executed'] is False and diagnosis['proof_acceptance'] is False and diagnosis['full_port_complete'] is False and 'runtime improvement' in diagnosis['limits'])
tools = json.loads(raws[str(H / 'source-tool-collection.json')])
returned = tools['returned']
check('author_tool_success_records_candidate_only', returned['exit_code'] == 0 and json.loads(returned['output'])['candidate']['sha256'] == '51671305ba1c9b5ea92a060a8461e0be228f1f1f839b5f25d3ea70dd1f6a564d' and tools['compiler_executed'] is False)
self_raw = Path(__file__).read_bytes()
checked[str(Path(__file__))] = hashlib.sha256(self_raw).hexdigest()
report = {
    'schema': 'pool_copy0_body_controlled_reduction_independent_source_review_v1',
    'reviewer': '/root/v8_binder_resume',
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat().replace('+00:00', 'Z'),
    'before': {'path': str(H / 'before/AguaLArenaPoolCopy0.v'), 'sha256': '31b28fa5d3ce18ed663188c376c601727b74afc568075b0997d8c0092a0dc280'},
    'candidate': {'path': str(H / 'after/AguaLArenaPoolCopy0.v'), 'sha256': '51671305ba1c9b5ea92a060a8461e0be228f1f1f839b5f25d3ea70dd1f6a564d'},
    'source_review_passed': True,
    'blocking_findings': [],
    'check_count': len(checks),
    'checks': checks,
    'checked_files': checked,
    'conversion_review': [
        'Unfold poolCopy0Body, then the outer step Seq branch: bind (step Call s) (fun outcome => normal tail-step, otherwise unchanged Ok outcome).',
        'Unfold only step Call. Its leading bind evaluates evalArgs [Var 1] s to Ok [locals s 1] by Var, singleton-list and bind equations.',
        'The remaining Call expression is bind (invoke p (exec p fuel) "pool_alloc0" [locals s 1] s) (fun (values,mid) => Ok (Normal,setLocs mid [2%nat] values)).',
        'Substitution yields the exact nested bind in the candidate. No bind associativity lemma, changed state, changed fuel, result assumption, or loop unfolding is required for this source-level derivation.',
        'Only the original initial reduction tactic is replaced. All bytes before it and after it, including both theorem statements, imports, unchanged later conversion tactics, second proof and Print Assumptions commands, are conserved.'
    ],
    'scope': 'Independent finite source-byte and definition-equation inspection only. The reviewed candidate was not compiled or kernel checked. The exact Coq/Rocq elaborator conversion and proof success remain to be tested by root under separately authorized admission.',
    'timing_assessment': 'Unconfirmed hypothesis only: broad initial cbn may expose the embedded copy loop before destructing invoke. Root reports an empty stderr and a 300-second timeout; neither locates the stalled tactic. This review did not inspect actual failure payloads or measure candidate runtime. Unchanged later reductions may still be expensive.',
    'runtime_evidence_independently_read': False,
    'canonical_target_read_or_modified': False,
    'reference_sources_read': True,
    'failed_build_read_or_modified': False,
    'compiler_executed': False,
    'candidate_proof_checked': False,
    'kernel_audit_executed': False,
    'performance_improvement_confirmed': False,
    'proof_acceptance': False,
    'full_port_complete': False,
}
target = C / 'pool-copy0-body-reduction-independent-source-review-v1.json'
raw = (json.dumps(report, indent=2, sort_keys=True) + '\n').encode()
with target.open('xb') as f:
    f.write(raw)
print(json.dumps({'report': {'path': str(target), 'sha256': hashlib.sha256(raw).hexdigest()}, 'check_count': len(checks), 'checked_files': len(checked), 'source_review_passed': True, 'proof_acceptance': False, 'full_port_complete': False}, sort_keys=True))
