(** End-to-end metadata observation at this seam: a successful independent
    graph denotation and the concrete count/column relations determine the
    result of the literal source level-hasParam reader. Local row equations
    are explicit and still need preservation through whole arena execution. *)
From Stdlib Require Import Bool.Bool.
From ConLeche Require Import X64Words AguaLArenaHandleTagTable AguaLArenaLevelColumnCode
  AguaLArenaLevelGraph AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof
  AguaLArenaLevelPhysical AguaLArenaLevelPhysicalMetadata
  AguaLArenaLevelMetadataEquations AguaLArenaLevelLocalRows.
Import X64Words AguaLArenaHandleTagTable AguaLArenaLevelColumnCode
  AguaLArenaLevelGraph AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof
  AguaLArenaLevelPhysical AguaLArenaLevelPhysicalMetadata
  AguaLArenaLevelMetadataEquations AguaLArenaLevelLocalRows.
Unset Implicit Arguments.
Module AguaLArenaLevelMetadataSemantics.
Theorem level_denotes_view N names graph h a : LevelDenotes N names graph h a ->
  exists node d,levelView graph h=Some (node,d).
Proof. intros D; destruct D; eauto. Qed.
Theorem physical_level_hasparam N names graph m h a :
  LevelObserved graph m ->
  LocalLevelRows graph (persistentLevels graph) -> LocalLevelRows graph (scratchLevels graph) ->
  LevelDenotes N names graph h a ->
  levelHasParam arenaTagTable m h=boolWord (treeHasParam N a).
Proof.
  intros Obs P S D; destruct (level_denotes_view N names graph h a D) as [node [d View]].
  rewrite (graph_metadata_physical graph m h node d Obs View).
  apply (graph_hasparam_semantics N names); [now apply local_rows_metadata|exact D].
Qed.
Theorem evaluated_level_hasparam N names graph m fuel h a :
  LevelObserved graph m ->
  LocalLevelRows graph (persistentLevels graph) -> LocalLevelRows graph (scratchLevels graph) ->
  denoteLevel N names graph fuel h=Some a ->
  levelHasParam arenaTagTable m h=boolWord (treeHasParam N a).
Proof.
  intros Obs P S E; apply (physical_level_hasparam N names graph m h a Obs P S).
  eapply denote_level_sound; exact E.
Qed.
Print Assumptions physical_level_hasparam.
Print Assumptions evaluated_level_hasparam.
End AguaLArenaLevelMetadataSemantics.
