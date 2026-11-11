(** Successful execution of the actual inline reader returns semantic
    hasParam for a constructed finite level graph, with no caller-supplied
    recursive interpretation or local metadata-equation premise. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleTagTable AguaLArenaLevelColumnCode
  AguaLArenaLevelColumnRead AguaLArenaLevelGraph AguaLArenaLevelDenotation AguaLArenaLevelPhysical
  AguaLArenaLevelConstruction AguaLArenaLevelMetadataEquations.
Import X64Words AguaL AguaLArenaHandleTagTable AguaLArenaLevelColumnCode AguaLArenaLevelColumnRead
  AguaLArenaLevelGraph AguaLArenaLevelDenotation AguaLArenaLevelPhysical AguaLArenaLevelConstruction
  AguaLArenaLevelMetadataEquations.
Unset Implicit Arguments.
Module AguaLArenaLevelConstructedReader.
Theorem constructed_reader_execution N names graph p k state r final a :
  LevelConstructed graph -> LevelObserved graph (heap state) ->
  LevelDenotes N names graph (locals state 1) a ->
  step p k (levelColumnRead arenaTagTable) state=Ok (r,final) ->
  r=Normal /\ heap final=heap state /\ locals final 5=boolWord (treeHasParam N a) /\
  (forall j,(j<5)%nat -> locals final j=locals state j).
Proof.
  intros Built Obs D Run.
  destruct (level_column_read p k arenaTagTable state r final Run) as [Signal [Memory [Value Frame]]].
  rewrite (constructed_level_hasparam N names graph (heap state) (locals state 1) a Built Obs D) in Value.
  exact (conj Signal (conj Memory (conj Value Frame))).
Qed.
Print Assumptions constructed_reader_execution.
End AguaLArenaLevelConstructedReader.
