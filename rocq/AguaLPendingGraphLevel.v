(** Level observations at a real worker input. The scratch graph is
    deliberately open there, and its five row lists are empty. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema
  AguaLArenaSchemas AguaLArenaStoreReadFrame AguaLArenaColumns AguaLArenaLevelGraph
  AguaLArenaLevelPhysical AguaLArenaLevelStores AguaLArenaLevelMetadataPreservation
  AguaLArenaLevelScratchInvariant AguaLArenaLevelGraphExtension
  AguaLArenaScratchResetMemory AguaLPendingGraphBoundary AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema
  AguaLArenaSchemas AguaLArenaStoreReadFrame AguaLArenaColumns AguaLArenaLevelGraph
  AguaLArenaLevelPhysical AguaLArenaLevelStores AguaLArenaLevelMetadataPreservation
  AguaLArenaLevelScratchInvariant AguaLArenaLevelGraphExtension
  AguaLArenaScratchResetMemory AguaLPendingGraphBoundary.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingGraphLevel.

Lemma column A I D fallback a f m t tb :
  words t (tierA a (W 0)) = words m (tierA a (W 0)) ->
  ColumnRelation A I D fallback a f m (W 0) tb ->
  ColumnRelation A I D fallback a f t (W 0) tb.
Proof. intro E. unfold ColumnRelation,readWord. now rewrite E. Qed.

Lemma persistent rows m t :
  Stable m t -> LevelTierObserved rows m (W 0) -> LevelTierObserved rows t (W 0).
Proof.
  intros [C [A _]] [Zero Succ Max IMax Param Scol Mcol Icol]. constructor.
  - exact (eq_trans (f_equal U (C CZero)) Zero).
  - exact (eq_trans (f_equal U (C CSucc)) Succ).
  - exact (eq_trans (f_equal U (C CMax)) Max).
  - exact (eq_trans (f_equal U (C CIMax)) IMax).
  - exact (eq_trans (f_equal U (C CParam)) Param).
  - eapply column; [apply A;discriminate|exact Scol].
  - eapply column; [apply A;discriminate|exact Mcol].
  - eapply column; [apply A;discriminate|exact Icol].
Qed.

Lemma empty m f t :
  Reset m f t -> LevelTierObserved emptyLevelTables t (W 1).
Proof.
  intros [Room F].
  assert (Empty : forall c, U (count (constructorSchema c) t (W 1)) = 0).
  { intro c. rewrite (read_frame_count _ _ _ (stores _ _ F c) (W 1) eq_refl).
    rewrite reset_empty by exact Room. reflexivity. }
  constructor.
  - exact (Empty CZero).
  - exact (Empty CSucc).
  - exact (Empty CMax).
  - exact (Empty CIMax).
  - exact (Empty CParam).
  - apply column_empty.
  - apply column_empty.
  - apply column_empty.
Qed.

Lemma observe graph m t :
  LevelObserved graph m -> Reset m (W 1) t -> LevelObserved (enableLevelScratch graph) t.
Proof.
  intros [_ [Rows _]] R. destruct (stable _ _ _ R) as [Flag Same]. split.
  - rewrite Flag. reflexivity.
  - exact (conj (persistent _ _ _ Same Rows) (empty _ _ _ R)).
Qed.

Lemma views graph : levelScratchOpen graph = false ->
  LevelViewsExtend graph (enableLevelScratch graph).
Proof.
  intros Closed h node d At. unfold enableLevelScratch.
  rewrite (level_view_reset_closed _ _ _ Closed). exact At.
Qed.

Local Opaque AguaCheckerSourceProgram invoke.
Theorem enter levels fuel s values t :
  LevelStores levels (heap s) -> LevelGraphInvariant levels -> levelScratchOpen levels = false ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "scratch_enter" [] s = Ok (values,t) ->
  LevelObserved (enableLevelScratch levels) (heap t) /\
  LevelScratchInvariant (enableLevelScratch levels) /\
  LevelViewsExtend levels (enableLevelScratch levels).
Proof.
  intros Stores Invariant Closed Run. split.
  - exact (observe levels _ _ (level_stores_observed _ _ Stores) (entry _ _ _ _ Run)).
  - exact (conj (enable_level_scratch_closed _ Closed Invariant) (views _ Closed)).
Qed.

End AguaLPendingGraphLevel.
Print Assumptions AguaLPendingGraphLevel.enter.
