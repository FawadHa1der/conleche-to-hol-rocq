(** A real parameter append preserves all other complete level tables,
    and the new parameter table joins them in the same finite graph. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaLevelGraph AguaLArenaLevelGraphAppend AguaLArenaLevelStores
  AguaLArenaParamCallConstruction AguaLArenaProtectedObservations AguaLArenaProtectedLevelStores.
Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaGrowHash AguaLArenaWordAppend
  AguaLArenaLevelGraph AguaLArenaLevelGraphAppend AguaLArenaLevelStores AguaLArenaParamCallConstruction
  AguaLArenaProtectedObservations AguaLArenaProtectedLevelStores.
Unset Implicit Arguments.
Module AguaLArenaParamLevelStores.
Theorem param_after_level_stores graph m mf scratch key :
  ConstructorFrame CParam m mf -> LevelStores graph m ->
  WordStore word LevelKind (constructorSchema CParam) fnvWord mf (levelScratchOpen graph)
    (paramRows (persistentLevels (paramAfter graph m scratch key)))
    (paramRows (scratchLevels (paramAfter graph m scratch key))) ->
  LevelStores (paramAfter graph m scratch key) mf.
Proof.
  intros Frame [Zero [Succ [Max [IMax Param]]]] Store.
  pose proof (protected_level_nullary CParam m mf _ _ _ ltac:(discriminate) Frame Zero) as Z.
  pose proof (protected_word_column word LevelKind CParam CSucc 55 (W 0) (fun x=>x) fnvWord m mf _ _ _
    ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Frame Succ) as S.
  pose proof (protected_packed_column word LevelKind CParam CMax 56 (W 0) (fun x=>x) fnvPair m mf _ _ _
    ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Frame Max) as M.
  pose proof (protected_packed_column word LevelKind CParam CIMax 57 (W 0) (fun x=>x) fnvPair m mf _ _ _
    ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Frame IMax) as I.
  destruct scratch; exact (conj Z (conj S (conj M (conj I Store)))).
Qed.
Print Assumptions param_after_level_stores.
End AguaLArenaParamLevelStores.
