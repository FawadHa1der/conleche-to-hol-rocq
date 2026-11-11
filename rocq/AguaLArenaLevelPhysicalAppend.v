(** The new metadata in all five logical constructor appends is exactly the
    value computed by the physical source readers. Thus equation preservation
    no longer requires a caller to guess or certify the new annotation. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaLArenaHandleTagTable
  AguaLArenaLevelColumnCode AguaLArenaLevelGraph AguaLArenaLevelPhysical
  AguaLArenaLevelPhysicalMetadata AguaLArenaLevelGraphAppend AguaLArenaLevelGraphClosed
  AguaLArenaLevelMetadataEquations AguaLArenaLevelMetadataPreservation.
Import X64Words X64CompilerBin AguaLArenaHandleTagTable AguaLArenaLevelColumnCode
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelPhysicalMetadata
  AguaLArenaLevelGraphAppend AguaLArenaLevelGraphClosed AguaLArenaLevelMetadataEquations
  AguaLArenaLevelMetadataPreservation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLevelPhysicalAppend.
Definition physicalNodeMetadata table m node := match node with
| NodeZero=>W 0 | NodeParam _=>W 1
| NodeSucc u=>levelHasParam table m u
| NodeMax u v | NodeIMax u v=>evalBin BOr (levelHasParam table m u) (levelHasParam table m v)
end.
Local Opaque U W levelHasParam graphHasParam.
Theorem physical_node_metadata graph m node : LevelObserved graph m -> NodeChildrenPresent graph node ->
  physicalNodeMetadata arenaTagTable m node=nodeMetadata graph node.
Proof.
  intros Obs; destruct node; cbn [NodeChildrenPresent physicalNodeMetadata nodeMetadata].
  - intros _; reflexivity.
  - intros [n [d V]]; exact (graph_metadata_physical graph m child n d Obs V).
  - intros [[n [d V]] [n' [d' V']]].
    rewrite (graph_metadata_physical graph m left n d Obs V),
      (graph_metadata_physical graph m right n' d' Obs V'); reflexivity.
  - intros [[n [d V]] [n' [d' V']]].
    rewrite (graph_metadata_physical graph m left n d Obs V),
      (graph_metadata_physical graph m right n' d' Obs V'); reflexivity.
  - intros _; reflexivity.
Qed.
Theorem physical_append_level_invariant graph m scratch node handle :
  LevelGraphInvariant graph -> LevelObserved graph m -> NodeChildrenPresent graph node ->
  LevelGraphInvariant (appendLevelGraph graph scratch node (physicalNodeMetadata arenaTagTable m node) handle).
Proof.
  intros Inv Obs Children; rewrite (physical_node_metadata graph m node Obs Children).
  now apply append_level_graph_invariant.
Qed.
Print Assumptions physical_append_level_invariant.
End AguaLArenaLevelPhysicalAppend.
