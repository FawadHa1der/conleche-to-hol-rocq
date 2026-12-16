(** Transfer the persistent expression and universe-list tables at
    live indices only. The flushed scratch heap is discarded, so its
    syntax tables need no separate decoding assumption. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaStoreReadFrame
  AguaLArenaPool AguaLArenaPoolReadback AguaLArenaExprGraph AguaLArenaExprPhysical
  AguaLArenaExprObservation AguaLArenaExprReadFrame AguaLArenaUniverseListGraph
  AguaLArenaUniverseListPhysical AguaLArenaScratchResetMemory
  AguaLPendingGraphBoundary AguaLPendingGraphSyntax AguaLPendingGraphStore
  AguaLPendingPersistentFrame AguaLPendingPersistentLevel AguaLPendingPersistentSyntax.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaStoreReadFrame
  AguaLArenaPool AguaLArenaPoolReadback AguaLArenaExprGraph AguaLArenaExprPhysical
  AguaLArenaExprObservation AguaLArenaExprReadFrame AguaLArenaUniverseListGraph
  AguaLArenaUniverseListPhysical AguaLArenaScratchResetMemory
  AguaLPendingPersistentFrame AguaLPendingPersistentLevel AguaLPendingPersistentSyntax.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerSyntax.
Module B := AguaLPendingGraphBoundary.
Module G := AguaLPendingGraphSyntax.
Local Opaque constructorSchema scratchResetMemory.

Lemma live A I D (tb : table A I D) c m i key :
  U (count (constructorSchema c) m (W 0)) = Z.of_nat (List.length (nodes tb)) ->
  nth_error (nodes tb) (Z.to_nat (U i)) = Some key ->
  (U i <? U (count (constructorSchema c) m (W 0))) = true.
Proof.
  intros Count Row. apply Z.ltb_lt. rewrite Count.
  assert (InRange : (Z.to_nat (U i) < List.length (nodes tb))%nat)
    by (apply nth_error_Some;rewrite Row;discriminate).
  pose proof (U_range i). lia.
Qed.
Lemma lists tb m t : Frame m t -> PoolSlices m t ->
  UniverseListTierObserved tb m (W 0) -> UniverseListTierObserved tb t (W 0).
Proof.
  intros F Pool [Count Fields]. constructor.
  - rewrite (count_eq m t _ F). exact Count.
  - intros i key At.
    pose proof (AguaLPendingPersistentSyntax.lists m t F Pool i) as Eq.
    unfold physicalUniverseListRecord in Eq.
    rewrite (count_eq m t _ F), (live _ _ _ tb CLevels m i key Count At) in Eq.
    injection Eq as Same. rewrite Same. exact (Fields _ _ At).
Qed.

Lemma rows A tb c make m t : Frame m t -> PoolSlices m t ->
  ExprRowsObserved A tb c make m (W 0) -> ExprRowsObserved A tb c make t (W 0).
Proof.
  intros F Pool [Count Fields]. split.
  - rewrite (count_eq m t _ F). exact Count.
  - intros i key At. pose proof (record_eq m t F Pool c i) as Eq.
    unfold physicalExprRecord in Eq. rewrite (count_eq m t _ F), (live _ _ _ tb c m i key Count At) in Eq.
    rewrite Eq. exact (Fields _ _ At).
Qed.
Lemma expressions tb m t : Frame m t -> PoolSlices m t ->
  ExprTierObserved tb m (W 0) -> ExprTierObserved tb t (W 0).
Proof.
  intros F Pool Before. destruct Before. constructor; apply rows with (m:=m); assumption.
Qed.

Lemma lists_frame tb m t : B.Frame m t ->
  UniverseListTierObserved tb m (W 0) -> UniverseListTierObserved tb t (W 0).
Proof.
  intros F [Count Fields].
  assert (Pool : forall n base i, poolWordsFrom n t base i = poolWordsFrom n m base i).
  { induction n as [|n IH]; intros base i; [reflexivity|].
    cbn [poolWordsFrom]. rewrite IH. unfold poolRead,readWord. rewrite (B.arrays _ _ F) by discriminate.
    reflexivity. }
  pose proof (B.stores _ _ F CLevels) as FrameAt. constructor.
  - rewrite (read_frame_count _ _ _ FrameAt (W 0) eq_refl). exact Count.
  - intros i key At. unfold universeListRecord,poolWords.
    rewrite !(read_framed_field _ m t _ _ _ FrameAt),Pool. exact (Fields _ _ At).
Qed.
Lemma lists_reset graph m : bound (W 62) (words m (tier0 1)) = true ->
  UniverseListTierObserved (persistentUniverseLists graph) m (W 0) ->
  UniverseListsObserved (G.resetLists graph false) (scratchResetMemory m (W 0)).
Proof.
  intros Room [Count Fields]. split.
  - rewrite B.flag by exact Room. reflexivity.
  - split; constructor.
    + rewrite B.reset_count. exact Count.
    + intros i key At. unfold universeListRecord,poolWords.
      rewrite !AguaLPendingGraphStore.field_read,G.pool. exact (Fields _ _ At).
    + rewrite B.reset_empty by exact Room. reflexivity.
    + intros i key At. change (nth_error [] (Z.to_nat (U i)) = Some key) in At.
      rewrite nth_error_nil in At. discriminate.
Qed.
Lemma expressions_reset graph m : bound (W 62) (words m (tier0 1)) = true ->
  ExprTierObserved (persistentExprs graph) m (W 0) ->
  ExprObserved (G.resetExpr graph false) (scratchResetMemory m (W 0)).
Proof.
  intros Room Before. split.
  - rewrite B.flag by exact Room. reflexivity.
  - split.
    + destruct Before. constructor; apply G.rows; assumption.
    + constructor; apply G.empty_rows; exact Room.
Qed.

Theorem drop ul eg m t u : Frame m t -> PoolSlices m t -> B.Frame t u ->
  bound (W 62) (words u (tier0 1)) = true ->
  UniverseListTierObserved (persistentUniverseLists ul) m (W 0) ->
  ExprTierObserved (persistentExprs eg) m (W 0) ->
  UniverseListsObserved (G.resetLists ul false) (scratchResetMemory u (W 0)) /\
  ExprObserved (G.resetExpr eg false) (scratchResetMemory u (W 0)).
Proof.
  intros F Pool Flush Room Lists Expr. split.
  - exact (lists_reset ul u Room (lists_frame _ _ _ Flush (lists _ _ _ F Pool Lists))).
  - apply (expressions_reset eg u Room).
    refine (expr_tier_read_frame _ t u (W 0) eq_refl (B.stores _ _ Flush) _
      (expressions _ _ _ F Pool Expr)).
    intro address. unfold poolRead,readWord. rewrite (B.arrays _ _ Flush) by discriminate. reflexivity.
Qed.
End AguaLPendingWorkerSyntax.
Print Assumptions AguaLPendingWorkerSyntax.drop.
