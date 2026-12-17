(** Every value passed to promote_l belongs to the actual original
    source slice. A nested name promotion may grow the low pool.
    Each level is written at or above the end of the remaining source. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceState
  AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaWriteRecordValue
  AguaLArenaSlots AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPoolAlloc0
  AguaLArenaPoolReadback AguaLArenaUniverseListPoolBounded AguaLFrontIdGet
  AguaLPendingBasisWidth AguaLPendingPoolLists AguaLPendingWorkerPoolPrefix
  AguaLPendingPromoteCopy AguaLPendingTempListAfterPiLoop AguaLPendingTempListPiKeep
  AguaLPendingTempListPiWalk AguaLPendingTempListPiResult AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceState
  AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaWriteRecordValue
  AguaLArenaSlots AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPoolAlloc0
  AguaLArenaPoolReadback AguaLArenaUniverseListPoolBounded AguaLFrontIdGet.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListPiSource.
Local Notation P := AguaCheckerSourceProgram.
Module K := AguaLPendingTempListPiKeep.
Module L := AguaLPendingTempListAfterPiLoop.
Module V := AguaLPendingTempListPiWalk.
Module B := AguaLPendingPoolLists.
Module C := AguaLPendingPromoteCopy.
Local Opaque AguaCheckerSourceProgram W U exec invoke run poolIndex poolTier add sub set64.
Definition Ready m src n base :=
  PoolSmall m /\ C.SafeSlice m src n /\ U src + U n <= U base /\
  poolTier base = W 1 /\ U (poolIndex base) + U n < 1099511627776.
Lemma cursor m base v : alloc0Q (poolStore m base v) = alloc0Q m.
Proof.
  unfold alloc0Q,poolTop,poolSavedTop,poolStore.
  rewrite !read_word_set64_other by discriminate. reflexivity.
Qed.
Lemma shape m src n :
  X64Words.eqb n (W 0) = false ->
  poolWords m src n =
    poolRead m src :: poolWords m (add src (W 1)) (sub n (W 1)).
Proof.
  intro More. pose proof (AguaLPendingBasisWidth.pred _ More) as Pred.
  pose proof (U_range (sub n (W 1))) as Small.
  assert (Len : Z.to_nat (U n) = Datatypes.S (Z.to_nat (U (sub n (W 1))))) by lia.
  unfold poolWords. change (W 0) with (W (Z.of_nat 0)).
  rewrite !pool_words_sequence,Len. cbn [seq map]. rewrite add_zero.
  f_equal. rewrite <- seq_shift,map_map.
  apply map_ext. intro i. cbn [id]. rewrite add_assoc,add_word_constants,Nat2Z.inj_succ.
  replace (1 + Z.of_nat i) with (Z.succ (Z.of_nat i)) by lia. reflexivity.
Qed.
Lemma advance k depth src n base m h vs t :
  X64Words.eqb n (W 0) = false ->
  run P k "promote_l" [depth;h] m = Ok (vs,t) ->
  Ready m src n base ->
  Ready (poolStore t base (hd (W 0) vs))
    (add src (W 1)) (sub n (W 1)) (add base (W 1)) /\
  poolWords m src n =
    poolRead m src :: poolWords (poolStore t base (hd (W 0) vs))
      (add src (W 1)) (sub n (W 1)).
Proof.
  intros More Run (Small & Safe & Before & High & Room).
  destruct (K.level _ _ _ _ _ _ Run Small) as [Next Frame].
  destruct (Frame _ _ Safe) as [SafeT Same].
  pose proof (AguaLPendingBasisWidth.pred _ More) as Pred.
  pose proof (U_range (sub n (W 1))) as Positive.
  assert (Src : U (add src (W 1)) = U src + 1).
  { rewrite add_unsigned,one_unsigned. apply Z.mod_small.
    pose proof (U_range src). pose proof (U_range base). lia. }
  assert (Base : U (add base (W 1)) = U base + 1).
  { rewrite pool_slice_add_unsigned by (rewrite one_unsigned;lia). rewrite one_unsigned. reflexivity. }
  destruct (B.advance _ _ More Room) as [Tier Limit].
  split.
  - split;[unfold PoolSmall,poolStore;rewrite !size_set64;exact Next|]. split.
    + unfold C.SafeSlice in SafeT |- *. rewrite cursor,Src,Pred.
      destruct SafeT as [Zero|[Low|Upper]];[lia|right;left;lia|right;right;lia].
    + split;[lia|exact (conj (eq_trans Tier High) Limit)].
  - rewrite (shape m _ _ More).
    rewrite (shape t _ _ More),(shape m _ _ More) in Same.
    injection Same as _ Tail.
    rewrite (pool_words_prefix _ _ _ (add src (W 1)) (sub n (W 1))
      (AguaLPendingWorkerPoolPrefix.store t base (hd (W 0) vs) High) ltac:(lia)).
    rewrite Tail. reflexivity.
Qed.
Theorem member k depth src n base m j x u ys v :
  L.Iter k depth src n base m j x u ys v ->
  Ready m src n base -> List.In x (poolWords m src n).
Proof.
  intro Event. induction Event as
    [k depth src n base m h vs t More Load Run
    |k depth src n base m h vs t j x u ys v More Load Run Later IH]; intro Start.
  - rewrite (shape m src n More). left. exact (front_id_ld64 _ _ _ _ Load).
  - destruct (advance _ _ _ _ _ _ _ _ _ More Run Start) as [Next Eq].
    rewrite Eq. right. exact (IH Next).
Qed.
Theorem inputs k depth src n base m :
  Ready m src n base ->
  Forall AguaLPendingTempListPiResult.Direct (poolWords m src n) ->
  V.Inputs k depth src n base m.
Proof.
  intros Start Words j x u ys v Event.
  exact ((proj1 (Forall_forall _ _) Words) x
    (member _ _ _ _ _ _ _ _ _ _ _ Event Start)).
Qed.
End AguaLPendingTempListPiSource.
Print Assumptions AguaLPendingTempListPiSource.member
  AguaLPendingTempListPiSource.inputs.
