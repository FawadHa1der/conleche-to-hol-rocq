(** One shared physical invariant for all five complete level-cons stores.
    Each record table and hash table uses the same graph and scratch flag. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaGrowHash AguaLArenaNullaryAppend AguaLArenaWordAppend AguaLArenaColumnWordRelation
  AguaLArenaColumnPackedRelation AguaLArenaLevelGraph AguaLArenaLevelPhysical.
Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaGrowHash AguaLArenaNullaryAppend AguaLArenaWordAppend AguaLArenaColumnWordRelation
  AguaLArenaColumnPackedRelation AguaLArenaLevelGraph AguaLArenaLevelPhysical.
Unset Implicit Arguments.
Module AguaLArenaLevelStores.
Definition LevelStores graph m :=
  NullaryStore unit word LevelKind (constructorSchema CZero) m (levelScratchOpen graph)
    (zeroRows (persistentLevels graph)) (zeroRows (scratchLevels graph)) /\
  WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun x=>x) fnvWord m (levelScratchOpen graph)
    (succRows (persistentLevels graph)) (succRows (scratchLevels graph)) /\
  PackedColumnStore word LevelKind (constructorSchema CMax) 56 (W 0) (fun x=>x) fnvPair m (levelScratchOpen graph)
    (maxRows (persistentLevels graph)) (maxRows (scratchLevels graph)) /\
  PackedColumnStore word LevelKind (constructorSchema CIMax) 57 (W 0) (fun x=>x) fnvPair m (levelScratchOpen graph)
    (imaxRows (persistentLevels graph)) (imaxRows (scratchLevels graph)) /\
  WordStore word LevelKind (constructorSchema CParam) fnvWord m (levelScratchOpen graph)
    (paramRows (persistentLevels graph)) (paramRows (scratchLevels graph)).
Theorem level_stores_observed graph m : LevelStores graph m -> LevelObserved graph m.
Proof.
  intros [Zero [[Succ [SP SS]] [[Max [MP MS]] [[IMax [IP IS]] Param]]]].
  destruct Zero as [_ [Mode [ZP [ZS _]]]].
  destruct Succ as [_ [_ [UP [US _]]]].
  destruct Max as [_ [_ [MP' [MS' _]]]].
  destruct IMax as [_ [_ [IP' [IS' _]]]].
  destruct Param as [_ [_ [PP [PS _]]]].
  split; [exact Mode|split; constructor].
  - exact (proj1 ZP).
  - exact (proj1 UP).
  - exact (proj1 MP').
  - exact (proj1 IP').
  - exact (proj1 PP).
  - exact SP.
  - exact MP.
  - exact IP.
  - exact (proj1 ZS).
  - exact (proj1 US).
  - exact (proj1 MS').
  - exact (proj1 IS').
  - exact (proj1 PS).
  - exact SS.
  - exact MS.
  - exact IS.
Qed.
Print Assumptions level_stores_observed.
End AguaLArenaLevelStores.
