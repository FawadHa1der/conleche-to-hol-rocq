(** The iteration relation only follows actual source loads and successful
    recursive promote_l calls, carrying each changed heap into the next
    store. No distinctness or nonaliasing of source slots is required. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceState
  AguaLProtectedArray AguaLProtectedControlCell AguaLArenaMemory AguaLArenaWriteRecord
  AguaLArenaSchemaArrays AguaLArenaSlots AguaLArenaPool AguaLArenaPoolAddress
  AguaLArenaPromotionList AguaLFrontIdGet AguaLEnvPromoteCv AguaLPendingBasisWidth
  AguaLPendingScratchPool AguaCheckerSourceProgram AguaLPendingPoolLists AguaLArenaPoolPrefix AguaCheckerSourcePart045
  AguaCheckerSourcePart047 AguaCheckerSourcePart048 AguaLArenaPoolReadback
  AguaLPendingWorkerPoolPrefix AguaLPendingTempListFresh AguaLPendingTempHandles
  AguaLPendingTempListCopy AguaLPendingTempListAfterPiFrame AguaCheckerSourcePart042.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceState
  AguaLProtectedArray AguaLProtectedControlCell AguaLArenaMemory AguaLArenaWriteRecord
  AguaLArenaSchemaArrays AguaLArenaSlots AguaLArenaPool AguaLArenaPoolAddress
  AguaLArenaPromotionList AguaLFrontIdGet AguaLPendingScratchPool AguaLArenaPoolPrefix AguaLArenaPoolReadback
  AguaLPendingTempListFresh AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterPiLoop.
Local Notation P := AguaCheckerSourceProgram.
Import AguaLPendingPoolLists AguaLPendingTempListCopy.

Lemma code : lookup P "promote_l_pool" = Some AguaCheckerSourceFn1345.
Proof. reflexivity. Qed.
Lemma high : tierA 0 (W 1) = Tiered 0 true.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U.
Inductive Iter : nat -> word -> word -> word -> word -> mem ->
    nat -> word -> mem -> list word -> mem -> Prop :=
| Current k depth src n base m h vs t :
    X64Words.eqb n (W 0) = false ->
    ld64 m (tierA 0 (poolTier src)) (poolIndex src) = Ok h ->
    run P k "promote_l" [depth;h] m = Ok (vs,t) ->
    Iter (Datatypes.S k) depth src n base m k h m vs t
| Subsequent k depth src n base m h vs t j x u ys v :
    X64Words.eqb n (W 0) = false ->
    ld64 m (tierA 0 (poolTier src)) (poolIndex src) = Ok h ->
    run P k "promote_l" [depth;h] m = Ok (vs,t) ->
    Iter k depth (add src (W 1)) (sub n (W 1)) (add base (W 1))
      (poolStore t base (hd (W 0) vs)) j x u ys v ->
    Iter (Datatypes.S k) depth src n base m j x u ys v.
Lemma actual k depth src n base m j h u ys v :
  Iter k depth src n base m j h u ys v ->
  run P j "promote_l" [depth;h] u = Ok (ys,v).
Proof. intro Event. induction Event;assumption. Qed.
Definition Narrow k depth src n base m :=
  forall j h u ys v, Iter k depth src n base m j h u ys v -> Low (hd (W 0) ys).
Definition Preserve m t :=
  forall x, poolTier x = W 1 -> Low (poolRead m x) -> Low (poolRead t x).
Lemma prepend m u t base n x :
  poolTier base = W 1 ->
  X64Words.eqb n (W 0) = false ->
  words u (Tiered 0 true) = words m (Tiered 0 true) ->
  bound (poolIndex base) (words u (tierA 0 (poolTier base))) = true -> Low x ->
  Preserve (poolStore u base x) t ->
  Filled t (add base (W 1)) (sub n (W 1)) ->
  Preserve m t /\ Filled t base n.
Proof.
  intros Scratch More Frame Slot Small Later Tail. split.
  - intros a Top Before. apply Later;[exact Top|].
    unfold poolRead,poolStore. rewrite read_word_set64.
    match goal with
    | |- Low (if ?b then _ else _) => destruct b; [exact Small|]
    end.
    unfold readWord. rewrite Top,high,Frame.
    unfold poolRead,readWord in Before. rewrite Top,high in Before. exact Before.
  - intros j Index. pose proof (AguaLPendingBasisWidth.pred _ More) as Pred.
    destruct (Z.eq_dec j 0) as [->|Pos].
    + rewrite add_zero. apply Later;[exact Scratch|]. now rewrite put by exact Slot.
    + pose proof (Tail (j-1) ltac:(lia)) as NarrowTail.
      rewrite add_assoc,add_word_constants in NarrowTail.
      replace (1 + (j-1)) with j in NarrowTail by lia. exact NarrowTail.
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
Theorem copy k depth src n base m vs t :
  poolTier base = W 1 -> U (poolIndex base) + U n < 1099511627776 ->
  run P k "promote_l_pool" [depth;src;n;base] m = Ok (vs,t) ->
  Narrow k depth src n base m -> Preserve m t /\ Filled t base n.
Proof.
  revert src n base m vs t. induction k as [|k IH]; intros src n base m vs t Tier Room Run Width;
    destruct (@invoke_body _ _ _ _ _ _ _ _ code (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run))
      as (r & last & Body & _ & Last); [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn1345] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Zero; reduce_body Body.
  - injection Body as R End. subst last. injection Last as Eq. subst t.
    split;[intros a _ Small; exact Small|].
    apply X64Words.eqb_spec in Zero. subst n. intros j Inside. rewrite zero_unsigned in Inside. lia.
  - expand Body.
    destruct (ld64 m (tierA 0 (poolTier src)) (poolIndex src)) as [h|err] eqn:Load;
      reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. reduce_body Body.
    destruct (run P k "promote_l" [depth;h] m) as [[ys u]|err] eqn:Level;
      reduce_body Body; [|discriminate]. expand Body.
    rewrite (offset _ Tier) in Body.
    destruct (bound (poolIndex base) (words u (tierA 0 (poolTier base)))) eqn:Slot;
      reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. reduce_body Body. expand Body.
    lazymatch type of Body with
    | context [run ?prog ?fuel ?name ?args ?start] =>
      destruct (run prog fuel name args start) as [[rs out]|err] eqn:More;
        reduce_body Body; [|discriminate]
    end.
    change (run P k "promote_l_pool"
       [depth;add src (W 1);sub n (W 1);add base (W 1)] (poolStore u base (hd (W 0) ys))
       = Ok (rs,out)) in More.
    injection Body as R End. subst last. injection Last as Eq. subst t.
    pose proof (Width _ _ _ _ _ (Current _ _ _ _ base _ _ _ _ Zero Load Level)) as Small.
    destruct (advance _ _ Zero Room) as [Next Fits].
    assert (Tail : Narrow k depth (add src (W 1)) (sub n (W 1)) (add base (W 1))
        (poolStore u base (hd (W 0) ys))).
    { intros j x before answers after Trace. apply (Width j x before answers after).
      exact (Subsequent _ _ _ _ _ _ _ _ _ _ _ _ _ _ Zero Load Level Trace). }
    destruct (IH _ _ _ _ _ _ (eq_trans Next Tier) Fits More Tail) as [Keep FilledTail].
    exact (prepend m u out base n (hd (W 0) ys) Tier Zero
      (AguaLPendingTempListAfterPiFrame.level _ _ _ _ _ _ Level) Slot Small Keep FilledTail).
Qed.
End AguaLPendingTempListAfterPiLoop.
Print Assumptions AguaLPendingTempListAfterPiLoop.actual
  AguaLPendingTempListAfterPiLoop.copy.
