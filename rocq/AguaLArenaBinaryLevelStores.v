(** The actual max/imax record/column/growth footprint preserves every
    other complete level store, then joins the new metadata-bearing table. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaHandle
  AguaLArenaGrowHash AguaLArenaAppend AguaLArenaProtectedAppend AguaLArenaProtectedObservations
  AguaLArenaProtectedLevelStores AguaLArenaLevelStoreObservation AguaLArenaColumnOtherStore
  AguaLArenaNullaryAppend AguaLArenaWordAppend AguaLArenaColumnWordRelation AguaLArenaColumnPackedRelation
  AguaLArenaLevelGraph AguaLArenaLevelGraphAppend AguaLArenaLevelStores AguaLArenaBinaryCallConstruction AguaLArenaBinaryLevelObservation AguaLArenaPackKey.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaHandle AguaLArenaGrowHash
  AguaLArenaAppend AguaLArenaProtectedAppend AguaLArenaProtectedObservations AguaLArenaProtectedLevelStores
  AguaLArenaLevelStoreObservation AguaLArenaColumnOtherStore AguaLArenaNullaryAppend AguaLArenaWordAppend
  AguaLArenaColumnWordRelation AguaLArenaColumnPackedRelation AguaLArenaLevelGraph AguaLArenaLevelGraphAppend
  AguaLArenaLevelStores AguaLArenaBinaryCallConstruction AguaLArenaBinaryLevelObservation AguaLArenaPackKey.
Unset Implicit Arguments.
Module AguaLArenaBinaryLevelStores.
Local Opaque U W.
Theorem max_after_level_stores graph m mf scratch tier a b j : U tier<2 -> LevelStores graph m ->
  (forall x,arr x<>56%nat -> arr x<>11%nat -> words mf x=
    words (appendRecord (constructorSchema CMax) m tier [packKey a b] j (count (constructorSchema CMax) m tier) (packKey a b)) x) ->
  PackedColumnStore word LevelKind (constructorSchema CMax) 56 (W 0) (fun x=>x) fnvPair mf (levelScratchOpen graph)
    (maxRows (persistentLevels (binaryAfter graph m false scratch a b))) (maxRows (scratchLevels (binaryAfter graph m false scratch a b))) ->
  LevelStores (binaryAfter graph m false scratch a b) mf.
Proof.
  intros Tier [Zero [Succ [Max [IMax Param]]]] Frame Own.
  set (mid:=appendRecord (constructorSchema CMax) m tier [packKey a b] j (count (constructorSchema CMax) m tier) (packKey a b)) in *.
  assert (Append:ConstructorFrame CMax m mid) by (apply append_constructor_frame;exact Tier).
  assert (Z:NullaryStore unit word LevelKind (constructorSchema CZero) mf (levelScratchOpen graph)
    (zeroRows (persistentLevels graph)) (zeroRows (scratchLevels graph))).
  { eapply observed_nullary_store.
    - eapply (column_other_store_observation CMax CZero 56 mid mf); try discriminate; exact Frame.
    - eapply (protected_level_nullary CMax m mid); try discriminate; eassumption. }
  assert (S:WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun x=>x) fnvWord mf (levelScratchOpen graph)
    (succRows (persistentLevels graph)) (succRows (scratchLevels graph))).
  { eapply observed_word_column.
    - eapply (column_other_store_observation CMax CSucc 56 mid mf); try discriminate; exact Frame.
    - eapply (column_other_metadata CMax 56 55 mid mf); try discriminate; exact Frame.
    - eapply (protected_word_column word LevelKind CMax CSucc); try discriminate; eassumption. }
  assert (I:PackedColumnStore word LevelKind (constructorSchema CIMax) 57 (W 0) (fun x=>x) fnvPair mf (levelScratchOpen graph)
    (imaxRows (persistentLevels graph)) (imaxRows (scratchLevels graph))).
  { eapply observed_packed_column.
    - eapply (column_other_store_observation CMax CIMax 56 mid mf); try discriminate; exact Frame.
    - eapply (column_other_metadata CMax 56 57 mid mf); try discriminate; exact Frame.
    - eapply (protected_packed_column word LevelKind CMax CIMax); try discriminate; eassumption. }
  assert (P:WordStore word LevelKind (constructorSchema CParam) fnvWord mf (levelScratchOpen graph)
    (paramRows (persistentLevels graph)) (paramRows (scratchLevels graph))).
  { eapply observed_word_store.
    - eapply (column_other_store_observation CMax CParam 56 mid mf); try discriminate; exact Frame.
    - eapply (protected_word_store word LevelKind CMax CParam); try discriminate; eassumption. }
  destruct scratch; exact (conj Z (conj S (conj Own (conj I P)))).
Qed.
Print Assumptions max_after_level_stores.
Theorem imax_after_level_stores graph m mf scratch tier a b j : U tier<2 -> LevelStores graph m ->
  (forall x,arr x<>57%nat -> arr x<>13%nat -> words mf x=
    words (appendRecord (constructorSchema CIMax) m tier [packKey a b] j (count (constructorSchema CIMax) m tier) (packKey a b)) x) ->
  PackedColumnStore word LevelKind (constructorSchema CIMax) 57 (W 0) (fun x=>x) fnvPair mf (levelScratchOpen graph)
    (imaxRows (persistentLevels (binaryAfter graph m true scratch a b))) (imaxRows (scratchLevels (binaryAfter graph m true scratch a b))) ->
  LevelStores (binaryAfter graph m true scratch a b) mf.
Proof.
  intros Tier [Zero [Succ [Max [IMax Param]]]] Frame Own.
  set (mid:=appendRecord (constructorSchema CIMax) m tier [packKey a b] j (count (constructorSchema CIMax) m tier) (packKey a b)) in *.
  assert (Append:ConstructorFrame CIMax m mid) by (apply append_constructor_frame;exact Tier).
  assert (Z:NullaryStore unit word LevelKind (constructorSchema CZero) mf (levelScratchOpen graph)
    (zeroRows (persistentLevels graph)) (zeroRows (scratchLevels graph))).
  { eapply observed_nullary_store.
    - eapply (column_other_store_observation CIMax CZero 57 mid mf); try discriminate; exact Frame.
    - eapply (protected_level_nullary CIMax m mid); try discriminate; eassumption. }
  assert (S:WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun x=>x) fnvWord mf (levelScratchOpen graph)
    (succRows (persistentLevels graph)) (succRows (scratchLevels graph))).
  { eapply observed_word_column.
    - eapply (column_other_store_observation CIMax CSucc 57 mid mf); try discriminate; exact Frame.
    - eapply (column_other_metadata CIMax 57 55 mid mf); try discriminate; exact Frame.
    - eapply (protected_word_column word LevelKind CIMax CSucc); try discriminate; eassumption. }
  assert (M:PackedColumnStore word LevelKind (constructorSchema CMax) 56 (W 0) (fun x=>x) fnvPair mf (levelScratchOpen graph)
    (maxRows (persistentLevels graph)) (maxRows (scratchLevels graph))).
  { eapply observed_packed_column.
    - eapply (column_other_store_observation CIMax CMax 57 mid mf); try discriminate; exact Frame.
    - eapply (column_other_metadata CIMax 57 56 mid mf); try discriminate; exact Frame.
    - eapply (protected_packed_column word LevelKind CIMax CMax); try discriminate; eassumption. }
  assert (P:WordStore word LevelKind (constructorSchema CParam) fnvWord mf (levelScratchOpen graph)
    (paramRows (persistentLevels graph)) (paramRows (scratchLevels graph))).
  { eapply observed_word_store.
    - eapply (column_other_store_observation CIMax CParam 57 mid mf); try discriminate; exact Frame.
    - eapply (protected_word_store word LevelKind CIMax CParam); try discriminate; eassumption. }
  destruct scratch; exact (conj Z (conj S (conj M (conj Own P)))).
Qed.
Print Assumptions imax_after_level_stores.
Theorem binary_after_level_stores graph m mf imax scratch tier a b j : U tier<2 -> LevelStores graph m ->
  (forall x,arr x<>binaryColumn imax -> arr x<>slotArray (constructorSchema (binaryConstructor imax)) -> words mf x=
    words (appendRecord (constructorSchema (binaryConstructor imax)) m tier [packKey a b] j
      (count (constructorSchema (binaryConstructor imax)) m tier) (packKey a b)) x) ->
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x)
    fnvPair mf (levelScratchOpen graph)
    (binaryRows (persistentLevels (binaryAfter graph m imax scratch a b)) imax)
    (binaryRows (scratchLevels (binaryAfter graph m imax scratch a b)) imax) ->
  LevelStores (binaryAfter graph m imax scratch a b) mf.
Proof.
  destruct imax; [exact (imax_after_level_stores graph m mf scratch tier a b j)|exact (max_after_level_stores graph m mf scratch tier a b j)].
Qed.
Print Assumptions binary_after_level_stores.
End AguaLArenaBinaryLevelStores.
