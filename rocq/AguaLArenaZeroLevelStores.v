(** A real zero append preserves all other complete level tables,
    and the new zero table joins them in the same finite graph. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaNullaryAppend AguaLArenaLevelGraph AguaLArenaLevelGraphAppend AguaLArenaLevelStores
  AguaLArenaZeroCallConstruction AguaLArenaProtectedObservations AguaLArenaProtectedLevelStores.
Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaNullaryAppend
  AguaLArenaLevelGraph AguaLArenaLevelGraphAppend AguaLArenaLevelStores AguaLArenaZeroCallConstruction
  AguaLArenaProtectedObservations AguaLArenaProtectedLevelStores.
Unset Implicit Arguments.
Module AguaLArenaZeroLevelStores.
Theorem zero_after_level_stores graph m mf scratch :
  ConstructorFrame CZero m mf -> LevelStores graph m ->
  NullaryStore unit word LevelKind (constructorSchema CZero) mf (levelScratchOpen graph)
    (zeroRows (persistentLevels (zeroAfter graph scratch)))
    (zeroRows (scratchLevels (zeroAfter graph scratch))) ->
  LevelStores (zeroAfter graph scratch) mf.
Proof.
  intros Frame [Zero [Succ [Max [IMax Param]]]] Store.
  pose proof (protected_word_column word LevelKind CZero CSucc 55 (W 0) (fun x=>x) fnvWord m mf _ _ _
    ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Frame Succ) as S.
  pose proof (protected_packed_column word LevelKind CZero CMax 56 (W 0) (fun x=>x) fnvPair m mf _ _ _
    ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Frame Max) as M.
  pose proof (protected_packed_column word LevelKind CZero CIMax 57 (W 0) (fun x=>x) fnvPair m mf _ _ _
    ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Frame IMax) as I.
  pose proof (protected_word_store word LevelKind CZero CParam fnvWord m mf _ _ _ ltac:(discriminate) Frame Param) as P.
  destruct scratch; exact (conj Store (conj S (conj M (conj I P)))).
Qed.
Print Assumptions zero_after_level_stores.
End AguaLArenaZeroLevelStores.
