(** The recursive iw_pool copier consumes narrow source cells.
    Every written word is narrow, hence a later write at an
    overlapping destination cannot invalidate an earlier width. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceState
  AguaLProtectedArray AguaLProtectedControlCell AguaLArenaMemory AguaLArenaWriteRecord
  AguaLArenaSchemaArrays AguaLArenaSlots AguaLArenaPool AguaLArenaPoolAddress
  AguaLArenaPromotionList AguaLFrontIdGet AguaLEnvPromoteCv AguaLPendingBasisWidth
  AguaLPendingScratchPool AguaCheckerSourceProgram AguaLPendingPoolLists AguaLArenaPoolPrefix AguaCheckerSourcePart045
  AguaCheckerSourcePart047 AguaCheckerSourcePart048 AguaLArenaPoolReadback
  AguaLPendingWorkerPoolPrefix AguaLPendingTempListFresh AguaLPendingTempHandles
  AguaLPendingTempListCopy AguaLPendingTempListAfterCopy AguaLPendingTempListAfterIw
  AguaLPendingTempListScratchIwVector AguaLPendingBlockRecord AguaLPendingSliceCopies AguaCheckerSourcePart027.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceState
  AguaLProtectedArray AguaLProtectedControlCell AguaLArenaMemory AguaLArenaWriteRecord
  AguaLArenaSchemaArrays AguaLArenaSlots AguaLArenaPool AguaLArenaPoolAddress
  AguaLArenaPromotionList AguaLFrontIdGet AguaLPendingScratchPool AguaLArenaPoolPrefix AguaLArenaPoolReadback
  AguaLPendingTempListFresh AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListScratchIwCopy.
Local Notation P := AguaCheckerSourceProgram.
Import AguaLPendingTempListCopy AguaLPendingTempListAfterCopy.

Local Opaque AguaCheckerSourceProgram W U.

Definition Span m src n :=
  forall j x, 0 <= j < U n -> ld64 m (tier0 200) (add src (W j)) = Ok x -> Low x.
Lemma span m src n : AguaLPendingTempListScratchIwVector.Vector m src n -> Span m src n.
Proof.
  intros Before j v Here Load. rewrite <- (front_id_ld64 _ _ _ _ Load).
  exact (proj2 (Before j Here)).
Qed.
Lemma alloc k s args vs t src n :
  invoke P (exec P k) "pool_room" args s = Ok (vs,t) ->
  Span (heap s) src n -> Span (heap t) src n.
Proof.
  intros Call Source j x Index Read.
  assert (Closed : ArrayClosed 200 (fun f => String.eqb f "pool_room") P).
  { intros f fd Name Lookup. apply String.eqb_eq in Name. subst f.
    rewrite AguaLPendingSliceCopies.direct_code in Lookup. injection Lookup as Eq.
    subst fd. reflexivity. }
  unfold ld64 in Read. rewrite (call_array_preserved 200 (fun f => String.eqb f "pool_room") P k
    "pool_room" args s vs t Closed eq_refl Call
    (tier0 200) eq_refl) in Read. exact (Source j x Index Read).
Qed.
Lemma source m src n base v : Span m src n -> X64Words.eqb n (W 0) = false ->
  ld64 m (tier0 200) src = Ok v ->
  Low v /\ Span (poolStore m base v) (add src (W 1)) (sub n (W 1)).
Proof.
  intros Before More Load. pose proof (AguaLPendingBasisWidth.pred _ More) as Pred.
  pose proof (U_range (sub n (W 1))). split.
  - apply (Before 0 v); [lia|now rewrite add_zero].
  - intros j x Index Read. apply (Before (1+j) x);[lia|].
    unfold poolStore,ld64 in Read. rewrite words_set64_other in Read by discriminate.
    rewrite add_assoc,add_word_constants in Read. exact Read.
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
  run P k "iw_pool" [src;base;n] m = Ok (vs,t) ->
  Span m src n -> Preserve m t /\ Filled t base n.
Proof.
  revert src base n m vs t. induction k as [|k IH]; intros src base n m vs t Run Vector;
    destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingTempListAfterIw.copy_code (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run))
      as (r & last & Body & _ & Last); [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn0867] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Zero; reduce_body Body.
  - injection Body as R End. subst last. injection Last as Eq. subst t.
    split;[intros a Small; exact Small|].
    apply X64Words.eqb_spec in Zero. subst n. intros j Inside. rewrite zero_unsigned in Inside. lia.
  - expand Body.
    destruct (ld64 m (tier0 200) src) as [v|err] eqn:Load; reduce_body Body; [|discriminate]. expand Body.
    destruct (bound (poolIndex base) (words m (tierA 0 (poolTier base)))) eqn:Slot;
      reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. reduce_body Body. expand Body.
    set (mid := set64 m (tierA 0 (poolTier base)) (poolIndex base) v) in *.
    lazymatch type of Body with
    | context [run ?prog ?fuel ?name ?args ?start] =>
      destruct (run prog fuel name args start) as [[rs out]|err] eqn:More;
        reduce_body Body; [|discriminate]
    end.
    change (run P k "iw_pool" [add src (W 1);add base (W 1);sub n (W 1)] mid =
      Ok (rs,out)) in More.
    injection Body as R End. subst last. injection Last as Eq. subst t.
    destruct (source m src n base v Vector Zero Load) as [Small Tail].
    destruct (IH _ _ _ _ _ _ More Tail) as [Keep FilledTail].
    exact (AguaLPendingTempListAfterCopy.prepend m out base n v Zero Slot Small Keep FilledTail).
Qed.
End AguaLPendingTempListScratchIwCopy.
Print Assumptions AguaLPendingTempListScratchIwCopy.alloc AguaLPendingTempListScratchIwCopy.copy.
