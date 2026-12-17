(** The first er_from_iw output in tgt_stored_rules is the base of the
    rule level list. Check only the selected source slice in workspace 200.
    Allocation updates CTL[129], so that source is unchanged. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLArenaWriteRecord AguaLArenaPoolReadback AguaLArenaPromotionList
  AguaLEnvPromoteCv AguaLErecAlloc AguaCheckerErecAlloc AguaLPendingBlockCopy
  AguaLPendingBasisWidth AguaLPendingTempHandles AguaLPendingTempListScratchIwCopy
  AguaLPendingRuleStartFill.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLArenaWriteRecord AguaLArenaPoolReadback AguaLArenaPromotionList
  AguaLPendingRuleStartFill.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleStartIw.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U add sub X64Words.eqb bound set64 exec invoke run.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap] in H.

Local Notation Span := AguaLPendingTempListScratchIwCopy.Span.
Lemma allocation k n m vs t :
  run P k "erec_alloc" [n] m = Ok (vs,t) ->
  words t (tier0 136) = words m (tier0 136) /\
  words t (tier0 200) = words m (tier0 200).
Proof.
  intro Run. destruct (AguaLErecAlloc.execution _ _ _ _ _ _ _ checker_erec_alloc_lookup
    (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run))
    as (_ & base & _ & _ & _ & _ & _ & Last).
  cbn [heap] in Last. subst t. unfold AguaLErecAlloc.allocated.
  split; apply words_set64_other; discriminate.
Qed.
Lemma source m src n d v : Span m src n -> X64Words.eqb n (W 0) = false ->
  ld64 m (tier0 200) src = Ok v ->
  AguaLPendingTempHandles.Low v /\
  Span (set64 m (tier0 136) d v) (add src (W 1)) (sub n (W 1)).
Proof.
  intros Before More Load. pose proof (AguaLPendingBasisWidth.pred _ More) as Pred.
  pose proof (U_range (sub n (W 1))). split.
  - apply (Before 0 v); [lia|now rewrite add_zero].
  - intros j x Index Read. apply (Before (1+j) x);[lia|].
    unfold ld64 in Read. rewrite words_set64_other in Read by discriminate.
    rewrite add_assoc,add_word_constants in Read. exact Read.
Qed.
Lemma same_inputs m t src n : words t (tier0 200) = words m (tier0 200) ->
  Span m src n -> Span t src n.
Proof.
  intros Same Before j x Index Read. apply (Before _ x Index). unfold ld64 in Read.
  now rewrite Same in Read.
Qed.
Local Opaque ld64.
Lemma copy fuel d src n m vs t :
  run P fuel "er_from_iw_go" [d;src;n] m = Ok (vs,t) ->
  Span m src n -> Preserve m t /\ Filled t d n.
Proof.
  revert d src n m vs t.
  induction fuel as [|k IH]; intros d src n m vs t Run Input;
    destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingBlockCopy.iw_loop_code
      (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & _ & Final); [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaLPendingBlockCopy.copy_loop body] in Body.
  reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty; reduce_body Body.
  - injection Body as Signal StateEq. subst last.
    apply (f_equal heap) in Final. cbn [heap] in Final. subst t.
    exact (empty _ _ _ Empty).
  - destruct (ld64 m (tier0 200) src) as [v|err] eqn:Load; reduce_body Body; [|discriminate].
    destruct (bound d (words m (tier0 136))) eqn:Slot; reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setHeap] in Body.
    destruct (run P k "er_from_iw_go"
      [add d (W 1);add src (W 1);sub n (W 1)] (set64 m (tier0 136) d v))
      as [[rs next]|err] eqn:Tail; reduce_body Body; [|discriminate].
    injection Body as Signal StateEq. subst last.
    apply (f_equal heap) in Final. cbn [heap setHeap setLoc] in Final. subst t.
    destruct (source m src n d v Input Empty Load) as [Small Later].
    destruct (IH _ _ _ _ _ _ Tail Later) as [Keep Fill].
    exact (prepend _ _ _ _ _ Empty Slot Small Keep Fill).
Qed.
Theorem allocated fuel src n m vs t :
  run P fuel "er_from_iw" [src;n] m = Ok (vs,t) ->
  Span m src n ->
  vs = [hd (W 0) vs;n] /\ Preserve m t /\ Filled t (hd (W 0) vs) n.
Proof.
  intros Run Input. destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingBlockCopy.iw_code
    (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Values & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaLPendingBlockCopy.wrapper body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run P k "erec_alloc" [n] m)
    as [[bases mid]|err] eqn:Alloc; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run P k "er_from_iw_go" [hd (W 0) bases;src;n] mid)
    as [[rs next]|err] eqn:Walk; reduce_body Body; [|discriminate].
  injection Body as Signal StateEq. subst sig last vs.
  apply (f_equal heap) in Final. cbn [heap setLoc] in Final. subst t.
  destruct (allocation _ _ _ _ _ Alloc) as [Keep Work].
  pose proof (same_inputs _ _ _ _ Work Input) as Source.
  destruct (copy _ _ _ _ _ _ _ Walk Source) as [Later Fill].
  exact (conj eq_refl (conj (chain _ _ _ (frame _ _ Keep) Later) Fill)).
Qed.
End AguaLPendingRuleStartIw.
