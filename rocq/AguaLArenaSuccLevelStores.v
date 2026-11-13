(** The actual successor record/column/growth footprint preserves every
    other complete level store, then joins the new metadata-bearing table. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaHandle
  AguaLArenaGrowHash AguaLArenaAppend AguaLArenaProtectedAppend AguaLArenaProtectedObservations
  AguaLArenaProtectedLevelStores AguaLArenaLevelStoreObservation AguaLArenaColumnOtherStore
  AguaLArenaNullaryAppend AguaLArenaWordAppend AguaLArenaColumnWordRelation AguaLArenaColumnPackedRelation
  AguaLArenaLevelGraph AguaLArenaLevelGraphAppend AguaLArenaLevelStores AguaLArenaSuccCallConstruction.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaHandle AguaLArenaGrowHash
  AguaLArenaAppend AguaLArenaProtectedAppend AguaLArenaProtectedObservations AguaLArenaProtectedLevelStores
  AguaLArenaLevelStoreObservation AguaLArenaColumnOtherStore AguaLArenaNullaryAppend AguaLArenaWordAppend
  AguaLArenaColumnWordRelation AguaLArenaColumnPackedRelation AguaLArenaLevelGraph AguaLArenaLevelGraphAppend
  AguaLArenaLevelStores AguaLArenaSuccCallConstruction.
Unset Implicit Arguments.
Module AguaLArenaSuccLevelStores.
Local Opaque U W.
Theorem succ_after_level_stores graph m mf scratch tier key j : U tier<2 -> LevelStores graph m ->
  (forall a,arr a<>55%nat -> arr a<>7%nat -> words mf a=
    words (appendRecord (constructorSchema CSucc) m tier [key] j (count (constructorSchema CSucc) m tier) key) a) ->
  WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun x=>x) fnvWord mf (levelScratchOpen graph)
    (succRows (persistentLevels (succAfter graph m scratch key)))
    (succRows (scratchLevels (succAfter graph m scratch key))) ->
  LevelStores (succAfter graph m scratch key) mf.
Proof.
  intros Tier [Zero [Succ [Max [IMax Param]]]] Frame Own.
  set (mid:=appendRecord (constructorSchema CSucc) m tier [key] j (count (constructorSchema CSucc) m tier) key) in *.
  assert (Append:ConstructorFrame CSucc m mid) by (apply append_constructor_frame;exact Tier).
  assert (Z:NullaryStore unit word LevelKind (constructorSchema CZero) mf (levelScratchOpen graph)
    (zeroRows (persistentLevels graph)) (zeroRows (scratchLevels graph))).
  { eapply observed_nullary_store.
    - eapply (column_other_store_observation CSucc CZero 55 mid mf); try discriminate; exact Frame.
    - eapply (protected_level_nullary CSucc m mid); [discriminate|exact Append|exact Zero]. }
  assert (M:PackedColumnStore word LevelKind (constructorSchema CMax) 56 (W 0) (fun x=>x) fnvPair mf (levelScratchOpen graph)
    (maxRows (persistentLevels graph)) (maxRows (scratchLevels graph))).
  { eapply observed_packed_column.
    - eapply (column_other_store_observation CSucc CMax 55 mid mf); try discriminate; exact Frame.
    - eapply (column_other_metadata CSucc 55 56 mid mf); try discriminate; exact Frame.
    - eapply (protected_packed_column word LevelKind CSucc CMax); try discriminate; eassumption. }
  assert (I:PackedColumnStore word LevelKind (constructorSchema CIMax) 57 (W 0) (fun x=>x) fnvPair mf (levelScratchOpen graph)
    (imaxRows (persistentLevels graph)) (imaxRows (scratchLevels graph))).
  { eapply observed_packed_column.
    - eapply (column_other_store_observation CSucc CIMax 55 mid mf); try discriminate; exact Frame.
    - eapply (column_other_metadata CSucc 55 57 mid mf); try discriminate; exact Frame.
    - eapply (protected_packed_column word LevelKind CSucc CIMax); try discriminate; eassumption. }
  assert (P:WordStore word LevelKind (constructorSchema CParam) fnvWord mf (levelScratchOpen graph)
    (paramRows (persistentLevels graph)) (paramRows (scratchLevels graph))).
  { eapply observed_word_store.
    - eapply (column_other_store_observation CSucc CParam 55 mid mf); try discriminate; exact Frame.
    - eapply (protected_word_store word LevelKind CSucc CParam); [discriminate|exact Append|exact Param]. }
  destruct scratch; exact (conj Z (conj Own (conj M (conj I P)))).
Qed.
Print Assumptions succ_after_level_stores.
End AguaLArenaSuccLevelStores.
