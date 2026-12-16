(** All five level hash tables, all three name hash tables, and all three
    metadata columns survive a real reset with their new scratch flag. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation
  AguaLArenaNullaryAppend AguaLArenaWordAppend AguaLArenaPairFields AguaLArenaPairContracts
  AguaLArenaColumns AguaLArenaColumnWordRelation AguaLArenaColumnPackedRelation
  AguaLArenaNameGraph AguaLArenaNameStores AguaLArenaNameStoreObservation
  AguaLArenaNameStringRelation AguaLArenaNameNumberRelation AguaLArenaFingerprintGrowth
  AguaLArenaLevelGraph AguaLArenaLevelStores AguaLArenaLevelScratchInvariant
  AguaLArenaScratchResetMemory AguaLArenaScratchResetNameFrame AguaLArenaScratchResetPersistentTables
  AguaLPendingGraphBoundary AguaLPendingGraphLevel AguaLPendingGraphStore.
Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation
  AguaLArenaNullaryAppend AguaLArenaWordAppend AguaLArenaPairFields AguaLArenaPairContracts
  AguaLArenaColumns AguaLArenaColumnWordRelation AguaLArenaColumnPackedRelation
  AguaLArenaNameGraph AguaLArenaNameStores AguaLArenaNameStoreObservation
  AguaLArenaNameStringRelation AguaLArenaNameNumberRelation AguaLArenaFingerprintGrowth
  AguaLArenaLevelGraph AguaLArenaLevelStores AguaLArenaLevelScratchInvariant
  AguaLArenaScratchResetMemory AguaLArenaScratchResetNameFrame AguaLArenaScratchResetPersistentTables
  AguaLPendingGraphBoundary AguaLPendingGraphStore.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingGraphReset.

Definition resetNames graph on := NameGraph (persistentNames graph) emptyNameTables on.
Definition enabled f := negb (X64Words.eqb f (W 0)).
Local Opaque scratchResetMemory constructorSchema U W.

Lemma nullary A D k c m on p s f :
  NullaryStore A D k (constructorSchema c) m on p s ->
  bound (W 62) (words m (tier0 1)) = true ->
  NullaryStore A D k (constructorSchema c) (scratchResetMemory m f) (enabled f) p
    (empty A (handle k) D).
Proof.
  intros Store Room. apply (reset _ _ _ c _ _ _ _ _ _ _ _ f Store Room).
  - intros. exact I.
  - intros. reflexivity.
  - intros. assumption.
Qed.

Lemma single D k c hash m on p s f :
  WordStore D k (constructorSchema c) hash m on p s ->
  bound (W 62) (words m (tier0 1)) = true ->
  WordStore D k (constructorSchema c) hash (scratchResetMemory m f) (enabled f) p
    (empty word (handle k) D).
Proof.
  intros Store Room. apply (reset _ _ _ c _ _ _ _ _ _ _ _ f Store Room).
  - intros i a. rewrite field_read. trivial.
  - intro i. rewrite field_read. reflexivity.
  - intros i q. rewrite field_read. trivial.
Qed.

Lemma packed D k c hash m on p s f :
  PairStore D k (constructorSchema c) (packedFieldLow (constructorSchema c))
    (packedFieldHigh (constructorSchema c)) hash m on p s ->
  bound (W 62) (words m (tier0 1)) = true ->
  PairStore D k (constructorSchema c) (packedFieldLow (constructorSchema c))
    (packedFieldHigh (constructorSchema c)) hash (scratchResetMemory m f) (enabled f) p
    (empty (word*word) (handle k) D).
Proof.
  intros Store Room. apply (reset _ _ _ c _ _ _ _ _ _ _ _ f Store Room).
  - intros i a. unfold packedFieldLow,packedFieldHigh. rewrite field_read. trivial.
  - intro i. unfold packedFieldLow,packedFieldHigh. rewrite field_read. reflexivity.
  - intros i q. unfold packedFieldLow,packedFieldHigh. rewrite field_read. trivial.
Qed.

Theorem levels graph m f :
  LevelStores graph m -> bound (W 62) (words m (tier0 1)) = true ->
  LevelStores (resetLevelScratch graph (enabled f)) (scratchResetMemory m f).
Proof.
  intros [Zero [[Succ [SC _]] [[Max [MC _]] [[IMax [IC _]] Param]]]] Room.
  unfold LevelStores,resetLevelScratch.
  cbn [persistentLevels scratchLevels levelScratchOpen emptyLevelTables
    zeroRows succRows maxRows imaxRows paramRows].
  split; [exact (nullary _ _ _ CZero _ _ _ _ f Zero Room)|].
  split.
  - split; [exact (single _ _ CSucc _ _ _ _ _ f Succ Room)|]. split.
    + eapply AguaLPendingGraphLevel.column; [apply reset_array;discriminate|exact SC].
    + apply column_empty.
  - split.
    + split; [exact (packed _ _ CMax _ _ _ _ _ f Max Room)|]. split.
      * eapply AguaLPendingGraphLevel.column; [apply reset_array;discriminate|exact MC].
      * apply column_empty.
    + split.
      * split; [exact (packed _ _ CIMax _ _ _ _ _ f IMax Room)|]. split.
        -- eapply AguaLPendingGraphLevel.column; [apply reset_array;discriminate|exact IC].
        -- apply column_empty.
      * exact (single _ _ CParam _ _ _ _ _ f Param Room).
Qed.

Theorem names graph m f :
  NameStores graph m -> bound (W 62) (words m (tier0 1)) = true ->
  NameStores (resetNames graph (enabled f)) (scratchResetMemory m f).
Proof.
  intros [_ [Anon [Str Num]]] Room. apply name_stores_join.
  - exact (nullary _ _ _ CAnon _ _ _ _ f Anon Room).
  - apply (reset _ _ _ CStr _ _ _ _ _ _ _ _ f Str Room).
    + intros i a. apply (proj2 (scratch_reset_string_cons_record m f (W 0) i a)).
    + apply scratch_reset_string_hash.
    + intros i q. rewrite scratch_reset_string_hash. trivial.
  - apply (reset _ _ _ CNum _ _ _ _ _ _ _ _ f Num Room).
    + intros i a. apply (proj2 (scratch_reset_number_record m f (W 0) i a)).
    + apply scratch_reset_number_hash.
    + intros i q. rewrite scratch_reset_number_hash. trivial.
Qed.

End AguaLPendingGraphReset.
Print Assumptions AguaLPendingGraphReset.levels AguaLPendingGraphReset.names.
