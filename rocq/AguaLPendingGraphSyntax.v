(** Transfer live expression and universe-list rows through scratch reset.
    A newly empty scratch tier has no literal bodies or lists to recover. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaPairFields
  AguaLArenaPool AguaLArenaPoolReadback AguaLArenaUniverseListGraph
  AguaLArenaUniverseListPhysical AguaLArenaExprGraph AguaLArenaExprObservation
  AguaLArenaExprPhysical AguaLArenaExprReadFrame AguaLArenaExprBvarExtension
  AguaLArenaScratchResetMemory AguaLArenaScratchResetNameFrame
  AguaLPendingGraphBoundary AguaLPendingGraphStore AguaLPendingGraphReset.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaPairFields
  AguaLArenaPool AguaLArenaPoolReadback AguaLArenaUniverseListGraph
  AguaLArenaUniverseListPhysical AguaLArenaExprGraph AguaLArenaExprObservation
  AguaLArenaExprPhysical AguaLArenaExprReadFrame AguaLArenaExprBvarExtension
  AguaLArenaScratchResetMemory AguaLArenaScratchResetNameFrame
  AguaLPendingGraphBoundary AguaLPendingGraphReset.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingGraphSyntax.

Definition resetLists lists on := UniverseListGraph (persistentUniverseLists lists) (empty _ _ _) on.
Definition resetExpr graph on := ExprGraph (persistentExprs graph) emptyExprTables on.
Local Opaque constructorSchema scratchResetMemory.

Lemma pool n m f base i :
  poolWordsFrom n (scratchResetMemory m f) base i = poolWordsFrom n m base i.
Proof.
  revert i. induction n as [|n IH]; intro i; [reflexivity|].
  cbn [poolWordsFrom]. rewrite scratch_reset_pool_read,IH. reflexivity.
Qed.
Lemma lists graph m f :
  UniverseListsObserved graph m -> bound (W 62) (words m (tier0 1)) = true ->
  UniverseListsObserved (resetLists graph (enabled f)) (scratchResetMemory m f).
Proof.
  intros [_ [[Count Fields] _]] Room. split.
  - rewrite flag by exact Room. reflexivity.
  - split; constructor.
    + rewrite reset_count. exact Count.
    + intros i key At. unfold universeListRecord,poolWords.
      rewrite !AguaLPendingGraphStore.field_read,pool. exact (Fields i key At).
    + rewrite reset_empty by exact Room. reflexivity.
    + intros i key At. change (nth_error [] (Z.to_nat (U i)) = Some key) in At.
      rewrite nth_error_nil in At. discriminate.
Qed.

Lemma literal m f i :
  physicalExprLiteral (scratchResetMemory m f) (W 0) i = physicalExprLiteral m (W 0) i.
Proof.
  unfold physicalExprLiteral. rewrite !AguaLPendingGraphStore.field_read.
  rewrite (expr_pool_words_read_frame _ _ (scratch_reset_pool_read m f)),
    (expr_pool_bytes_read_frame _ _ (scratch_reset_pool_read m f)). reflexivity.
Qed.

Lemma fields c m f i :
  exprRecordFields c (scratchResetMemory m f) (W 0) i = exprRecordFields c m (W 0) i.
Proof.
  destruct c; cbn [exprRecordFields]; unfold packedFieldLow,packedFieldHigh;
    repeat rewrite AguaLPendingGraphStore.field_read; try reflexivity.
  now rewrite literal.
Qed.
Lemma rows A tb c make m f :
  ExprRowsObserved A tb c make m (W 0) ->
  ExprRowsObserved A tb c make (scratchResetMemory m f) (W 0).
Proof.
  intros [Count Fields]. split.
  - rewrite reset_count. exact Count.
  - intros i key At. rewrite fields. exact (Fields i key At).
Qed.
Lemma empty_rows A c make m f :
  bound (W 62) (words m (tier0 1)) = true ->
  ExprRowsObserved A (empty _ _ _) c make (scratchResetMemory m f) (W 1).
Proof.
  intro Room. split.
  - rewrite reset_empty by exact Room. reflexivity.
  - intros i key At. change (nth_error [] (Z.to_nat (U i)) = Some key) in At.
    rewrite nth_error_nil in At. discriminate.
Qed.
Theorem expressions graph m f :
  ExprObserved graph m -> bound (W 62) (words m (tier0 1)) = true ->
  ExprObserved (resetExpr graph (enabled f)) (scratchResetMemory m f).
Proof.
  intros [_ [Before _]] Room. split.
  - rewrite flag by exact Room. reflexivity.
  - split.
    + destruct Before. constructor; apply rows; assumption.
    + constructor; apply empty_rows; exact Room.
Qed.

(** After the word-size test, reason about an arbitrary decoded handle.
    No tier test depends on the reduction of 32-bit conversion. *)
Local Opaque U AguaLArenaHandle.tier decode isWide AguaLArenaHandle.tag AguaLArenaHandle.index.
Lemma lists_extend graph on : universeListsOpen graph = false ->
  UniverseListViewsExtend graph (resetLists graph on).
Proof.
  intros Closed h value View. unfold universeListView,universeListRowsAt in *.
  rewrite Closed in View. destruct (U h <? hmodulus); [|discriminate].
  cbv zeta in View |- *.
  set (decoded := (@decode LevelsKind h)) in *. clearbody decoded.
  destruct (tier decoded =? 0); [exact View|discriminate].
Qed.
Lemma expr_extend graph on : exprScratchOpen graph = false ->
  ExprViewsExtend graph (resetExpr graph on).
Proof.
  intros Closed h value View. unfold exprView,exprRowsAt in *.
  rewrite Closed in View. destruct (U h <? hmodulus); [|discriminate].
  cbv zeta in View |- *.
  set (decoded := (@decode ExprKind h)) in *. clearbody decoded.
  destruct (tier decoded =? 0); [exact View|discriminate].
Qed.

End AguaLPendingGraphSyntax.
