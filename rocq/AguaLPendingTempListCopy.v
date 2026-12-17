(** A successful spn_pool copies exactly the low entries supplied in
    array 144. Each later recursive write preserves the head of the
    destination slice. Adapted from AguaLPendingWorkerPoolPrefix. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceState
  AguaLProtectedArray AguaLProtectedControlCell AguaLArenaMemory AguaLArenaWriteRecord
  AguaLArenaSchemaArrays AguaLArenaSlots AguaLArenaPool AguaLArenaPoolAddress
  AguaLArenaPromotionList AguaLFrontIdGet AguaLEnvPromoteCv AguaLPendingBasisWidth
  AguaLPendingScratchPool AguaCheckerSourceProgram AguaLPendingPoolLists AguaLArenaPoolPrefix AguaCheckerSourcePart045
  AguaCheckerSourcePart047 AguaCheckerSourcePart048 AguaLArenaPoolReadback
  AguaLPendingWorkerPoolPrefix AguaLPendingTempListFresh AguaLPendingTempHandles.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceState
  AguaLProtectedArray AguaLProtectedControlCell AguaLArenaMemory AguaLArenaWriteRecord
  AguaLArenaSchemaArrays AguaLArenaSlots AguaLArenaPool AguaLArenaPoolAddress
  AguaLArenaPromotionList AguaLFrontIdGet AguaLPendingScratchPool AguaLArenaPoolPrefix AguaLArenaPoolReadback
  AguaLPendingTempListFresh AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListCopy.
Local Notation P := AguaCheckerSourceProgram.
Import AguaLPendingPoolLists.

Definition Span m src n :=
  forall j x, 0 <= j < U n -> ld64 m (tier0 144) (add src (W j)) = Ok x -> Low x.
Definition Filled m base n :=
  forall j, 0 <= j < U n -> Low (poolRead m (add base (W j))).
Local Opaque AguaCheckerSourceProgram W U.
Lemma payload m base n : Filled m base n -> Payload m base n.
Proof.
  intro All. unfold Payload,poolWords. change (W 0) with (W (Z.of_nat 0)).
  rewrite pool_words_sequence. apply Forall_forall. intros v InList.
  apply in_map_iff in InList as (i & Same & Inside). subst v. apply in_seq in Inside.
  apply All. lia.
Qed.
Lemma put m base x :
  bound (poolIndex base) (words m (tierA 0 (poolTier base))) = true ->
  poolRead (poolStore m base x) base = x.
Proof.
  intro Slot. unfold poolRead,poolStore.
  rewrite read_word_set64,tier_eq_refl,X64Words.eqb_refl,Slot. reflexivity.
Qed.
Lemma publish m base n v : Filled m base n ->
  Payload (set64 m (tier0 1) (W 0) v) base n.
Proof.
  intro All. unfold Payload. rewrite (words_same m _ base n).
  - exact (payload _ _ _ All).
  - intro u. apply words_set64_other. discriminate.
Qed.
Lemma single m base x v : Low x ->
  bound (poolIndex base) (words m (tierA 0 (poolTier base))) = true ->
  Payload (set64 (poolStore m base x) (tier0 1) (W 0) v) base (W 1).
Proof.
  intros Small Slot. apply publish. intros j Index. rewrite one_unsigned in Index.
  assert (j = 0) by lia. subst j. now rewrite add_zero,put by exact Slot.
Qed.
Lemma source m src n base v : Span m src n -> X64Words.eqb n (W 0) = false ->
  ld64 m (tier0 144) src = Ok v ->
  Low v /\ Span (poolStore m base v) (add src (W 1)) (sub n (W 1)).
Proof.
  intros Before More Load. pose proof (AguaLPendingBasisWidth.pred _ More) as Pred.
  pose proof (U_range (sub n (W 1))). split.
  - apply (Before 0 v); [lia|now rewrite add_zero].
  - intros j x Index Read. apply (Before (1+j) x);[lia|].
    unfold poolStore,ld64 in Read. rewrite words_set64_other in Read by discriminate.
    rewrite add_assoc,add_word_constants in Read. exact Read.
Qed.
Lemma prepend m t base n x :
  X64Words.eqb n (W 0) = false -> U (poolIndex base) + U n < 1099511627776 ->
  bound (poolIndex base) (words m (tierA 0 (poolTier base))) = true -> Low x ->
  PoolPrefixAgree (poolStore m base x) t (add base (W 1)) ->
  Filled t (add base (W 1)) (sub n (W 1)) -> Filled t base n.
Proof.
  intros More Room Slot Small Earlier Tail j Index.
  pose proof (AguaLPendingBasisWidth.pred _ More) as Pred.
  destruct (Z.eq_dec j 0) as [->|Pos].
  - rewrite add_zero,Earlier.
    + now rewrite put by exact Slot.
    + assert (One : U (poolIndex base) + U (W 1) < 1099511627776)
        by (rewrite one_unsigned;lia).
      rewrite (pool_slice_add_unsigned _ _ One),one_unsigned. lia.
  - pose proof (Tail (j-1) ltac:(lia)) as Narrow.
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
  poolTier base = W 1 -> U (poolIndex base) + U n < 1099511627776 ->
  run P k "spn_pool" [src;base;n] m = Ok (vs,t) ->
  Span m src n -> Filled t base n.
Proof.
  revert src base n m vs t. induction k as [|k IH]; intros src base n m vs t Tier Room Run Vector;
    destruct (@invoke_body _ _ _ _ _ _ _ _ copy_code (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run))
      as (r & last & Body & _ & Last); [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn1532] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Zero; reduce_body Body.
  - apply X64Words.eqb_spec in Zero. subst n. intros j Inside. rewrite zero_unsigned in Inside. lia.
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
    destruct (advance _ _ Zero Room) as [Next Fits].
    destruct (source m src n base v Vector Zero Load) as [Small Tail].
    refine (prepend m out base n v Zero Room Slot Small _ _).
    + exact (AguaLPendingWorkerPoolPrefix.copy_prefix _ _ _ _ _ _ _ (eq_trans Next Tier) Fits More).
    + exact (IH _ _ _ _ _ _ (eq_trans Next Tier) Fits More Tail).
Qed.
End AguaLPendingTempListCopy.
Print Assumptions AguaLPendingTempListCopy.copy.
