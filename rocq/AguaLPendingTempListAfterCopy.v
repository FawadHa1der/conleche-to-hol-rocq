(** Each spn_pool step writes a narrow value. Thus any narrow cell
    stays narrow even if a later position aliases it. No tier or
    cursor condition is needed for this width result. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceState
  AguaLProtectedArray AguaLProtectedControlCell AguaLArenaMemory AguaLArenaWriteRecord
  AguaLArenaSchemaArrays AguaLArenaSlots AguaLArenaPool AguaLArenaPoolAddress
  AguaLArenaPromotionList AguaLFrontIdGet AguaLEnvPromoteCv AguaLPendingBasisWidth
  AguaLPendingScratchPool AguaCheckerSourceProgram AguaLPendingPoolLists AguaLArenaPoolPrefix AguaCheckerSourcePart045
  AguaCheckerSourcePart047 AguaCheckerSourcePart048 AguaLArenaPoolReadback
  AguaLPendingWorkerPoolPrefix AguaLPendingTempListFresh AguaLPendingTempHandles
  AguaLPendingTempListCopy.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceState
  AguaLProtectedArray AguaLProtectedControlCell AguaLArenaMemory AguaLArenaWriteRecord
  AguaLArenaSchemaArrays AguaLArenaSlots AguaLArenaPool AguaLArenaPoolAddress
  AguaLArenaPromotionList AguaLFrontIdGet AguaLPendingScratchPool AguaLArenaPoolPrefix AguaLArenaPoolReadback
  AguaLPendingTempListFresh AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterCopy.
Local Notation P := AguaCheckerSourceProgram.
Import AguaLPendingPoolLists AguaLPendingTempListCopy.

Local Opaque AguaCheckerSourceProgram W U.
Definition Preserve m t := forall x, Low (poolRead m x) -> Low (poolRead t x).
Lemma prepend m t base n x :
  X64Words.eqb n (W 0) = false ->
  bound (poolIndex base) (words m (tierA 0 (poolTier base))) = true -> Low x ->
  Preserve (poolStore m base x) t ->
  Filled t (add base (W 1)) (sub n (W 1)) ->
  Preserve m t /\ Filled t base n.
Proof.
  intros More Slot Small Later Tail. split.
  - intros a Before. apply Later. unfold poolRead,poolStore. rewrite read_word_set64.
    match goal with
    | |- Low (if ?b then _ else _) => destruct b; [exact Small|exact Before]
    end.
  - intros j Index. pose proof (AguaLPendingBasisWidth.pred _ More) as Pred.
    destruct (Z.eq_dec j 0) as [->|Pos].
    + rewrite add_zero. apply Later. now rewrite put by exact Slot.
    + pose proof (Tail (j-1) ltac:(lia)) as Narrow.
      rewrite add_assoc,add_word_constants in Narrow. replace (1 + (j-1)) with j in Narrow by lia.
      exact Narrow.
Qed.
Local Opaque exec invoke run ld64 add sub X64Words.eqb set64 len64 bound.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs bind heap locals localsInit nth
       setHeap setLocs setLoc Nat.eqb hd tl negb] in H.
Local Lemma plus x y : evalBin BAdd x y = add x y.
Proof. reflexivity. Qed.
Local Lemma minus x y : evalBin BSub x y = sub x y.
Proof. reflexivity. Qed.
Local Lemma shifted x : evalBin BShr x (W 40) = poolTier x.
Proof. reflexivity. Qed.
Local Lemma masked x : evalBin BAnd x (W 1099511627775) = poolIndex x.
Proof. reflexivity. Qed.
Local Opaque poolTier poolIndex.
Local Ltac expand H :=
  repeat rewrite plus in H; repeat rewrite minus in H;
  repeat rewrite shifted in H; repeat rewrite masked in H.
Lemma copy k src base n m vs t :
  run P k "spn_pool" [src;base;n] m = Ok (vs,t) ->
  Span m src n -> Preserve m t /\ Filled t base n.
Proof.
  revert src base n m vs t. induction k as [|k IH]; intros src base n m vs t Run Vector;
    destruct (@invoke_body _ _ _ _ _ _ _ _ copy_code (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run))
      as (r & last & Body & _ & Last); [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn1532] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Zero; reduce_body Body.
  - injection Body as R End. subst last. injection Last as Eq. subst t.
    split;[intros a Small; exact Small|].
    apply X64Words.eqb_spec in Zero. subst n. intros j Inside. rewrite zero_unsigned in Inside. lia.
  - expand Body.
    destruct (ld64 m (tier0 144) src) as [v|err] eqn:Load; reduce_body Body; [|discriminate]. expand Body.
    destruct (bound (poolIndex base) (words m (tierA 0 (poolTier base)))) eqn:Slot;
      reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. reduce_body Body. expand Body.
    set (mid := set64 m (tierA 0 (poolTier base)) (poolIndex base) v) in *.
    lazymatch type of Body with
    | context [run ?prog ?fuel ?name ?args ?start] =>
      destruct (run prog fuel name args start) as [[rs out]|err] eqn:More;
        reduce_body Body; [|discriminate]
    end.
    change (run P k "spn_pool" [add src (W 1);add base (W 1);sub n (W 1)] mid =
      Ok (rs,out)) in More.
    injection Body as R End. subst last. injection Last as Eq. subst t.
    destruct (source m src n base v Vector Zero Load) as [Small Tail].
    destruct (IH _ _ _ _ _ _ More Tail) as [Keep FilledTail].
    exact (prepend m out base n v Zero Slot Small Keep FilledTail).
Qed.
End AguaLPendingTempListAfterCopy.
Print Assumptions AguaLPendingTempListAfterCopy.copy.
