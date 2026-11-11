(** Finite logical construction sequences for the proved table append model.
    Each step computes its metadata with the actual physical source reader.
    This is a logical store invariant theorem, not a claim that arbitrary
    whole checker executions already realize these construction steps. *)
From ConLeche Require Import X64Words AguaLArenaHandleTagTable AguaLArenaLevelColumnCode
  AguaLArenaLevelGraph AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof
  AguaLArenaLevelPhysical AguaLArenaLevelPhysicalMetadata AguaLArenaLevelGraphAppend
  AguaLArenaLevelGraphClosed AguaLArenaLevelMetadataEquations AguaLArenaLevelMetadataPreservation
  AguaLArenaLevelPhysicalAppend AguaLArenaLevelMetadataSemantics.
Import X64Words AguaLArenaHandleTagTable AguaLArenaLevelColumnCode AguaLArenaLevelGraph
  AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof AguaLArenaLevelPhysical
  AguaLArenaLevelPhysicalMetadata AguaLArenaLevelGraphAppend AguaLArenaLevelGraphClosed
  AguaLArenaLevelMetadataEquations AguaLArenaLevelMetadataPreservation
  AguaLArenaLevelPhysicalAppend AguaLArenaLevelMetadataSemantics.
Unset Implicit Arguments.
Module AguaLArenaLevelConstruction.
Inductive LevelConstructed : levelGraph->Prop :=
| constructed_empty : LevelConstructed emptyLevelGraph
| constructed_append graph m scratch node handle :
    LevelConstructed graph -> LevelObserved graph m -> NodeChildrenPresent graph node ->
    LevelConstructed (appendLevelGraph graph scratch node (physicalNodeMetadata arenaTagTable m node) handle).
Theorem constructed_level_invariant graph : LevelConstructed graph -> LevelGraphInvariant graph.
Proof.
  intros Built; induction Built.
  - apply empty_level_graph_invariant.
  - eapply physical_append_level_invariant; eassumption.
Qed.
Theorem constructed_level_hasparam N names graph m h a :
  LevelConstructed graph -> LevelObserved graph m -> LevelDenotes N names graph h a ->
  levelHasParam arenaTagTable m h=boolWord (treeHasParam N a).
Proof.
  intros Built Obs D; destruct (constructed_level_invariant graph Built) as [_ [_ Equations]].
  destruct (level_denotes_view N names graph h a D) as [node [d V]].
  rewrite (graph_metadata_physical graph m h node d Obs V).
  eapply graph_hasparam_semantics; eassumption.
Qed.
Theorem constructed_evaluated_hasparam N names graph m fuel h a :
  LevelConstructed graph -> LevelObserved graph m -> denoteLevel N names graph fuel h=Some a ->
  levelHasParam arenaTagTable m h=boolWord (treeHasParam N a).
Proof.
  intros Built Obs E; apply (constructed_level_hasparam N names graph m h a Built Obs).
  eapply denote_level_sound; exact E.
Qed.
Print Assumptions constructed_level_hasparam.
Print Assumptions constructed_evaluated_hasparam.
End AguaLArenaLevelConstruction.
