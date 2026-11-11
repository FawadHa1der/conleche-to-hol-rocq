(** The local metadata equations are constructed through every level
    append, from the empty graph, using only existing child views and the
    same child metadata values computed by the proven physical readers. *)
From ConLeche Require Import X64Words AguaLArenaLevelGraph AguaLArenaLevelGraphExtension
  AguaLArenaLevelGraphAppend AguaLArenaLevelNodeAppendCases AguaLArenaLevelGraphAppendCases
  AguaLArenaLevelGraphClosed AguaLArenaLevelMetadataEquations.
Import X64Words AguaLArenaLevelGraph AguaLArenaLevelGraphExtension
  AguaLArenaLevelGraphAppend AguaLArenaLevelNodeAppendCases AguaLArenaLevelGraphAppendCases
  AguaLArenaLevelGraphClosed AguaLArenaLevelMetadataEquations.
Unset Implicit Arguments.
Module AguaLArenaLevelMetadataPreservation.
Local Opaque U W levelView.
Theorem graph_metadata_extend before after h : LevelViewsExtend before after ->
  LevelPresent before h -> graphHasParam after h=graphHasParam before h.
Proof.
  intros Ext [node [d V]]; unfold graphHasParam; rewrite V,(Ext h node d V); reflexivity.
Qed.
Local Opaque graphHasParam.
Theorem node_metadata_extend before after node : LevelViewsExtend before after ->
  NodeChildrenPresent before node -> nodeMetadata after node=nodeMetadata before node.
Proof.
  intros Ext; destruct node; cbn [NodeChildrenPresent nodeMetadata].
  - intros _; reflexivity.
  - now apply graph_metadata_extend.
  - intros [A B]; rewrite (graph_metadata_extend before after _ Ext A),
      (graph_metadata_extend before after _ Ext B); reflexivity.
  - intros [A B]; rewrite (graph_metadata_extend before after _ Ext A),
      (graph_metadata_extend before after _ Ext B); reflexivity.
  - intros _; reflexivity.
Qed.
Lemma node_metadata_stored graph node :
  nodeStoredMetadata node (nodeMetadata graph node)=nodeMetadata graph node.
Proof. destruct node; reflexivity. Qed.
Theorem append_level_metadata graph scratch new handle : LevelGraphSized graph ->
  LevelGraphClosed graph -> MetadataEquations graph -> NodeChildrenPresent graph new ->
  MetadataEquations (appendLevelGraph graph scratch new (nodeMetadata graph new) handle).
Proof.
  intros Sized Closed Equations Children h node d View.
  pose proof (level_graph_views_extend graph _
    (append_level_graph_extend graph scratch new (nodeMetadata graph new) handle Sized)) as Ext.
  destruct (level_graph_append_cases graph scratch new (nodeMetadata graph new) handle h node d Sized View)
    as [Old|[Same Meta]].
  - rewrite (node_metadata_extend graph _ node Ext (Closed h node d Old)); exact (Equations h node d Old).
  - subst node; rewrite Meta,node_metadata_stored,(node_metadata_extend graph _ new Ext Children); reflexivity.
Qed.
Definition LevelGraphInvariant graph :=
  LevelGraphSized graph /\ LevelGraphClosed graph /\ MetadataEquations graph.
Theorem empty_level_graph_invariant : LevelGraphInvariant emptyLevelGraph.
Proof.
  split; [apply empty_level_graph_sized|split; [apply empty_level_graph_closed|apply metadata_equations_empty]].
Qed.
Theorem append_level_graph_invariant graph scratch new handle :
  LevelGraphInvariant graph -> NodeChildrenPresent graph new ->
  LevelGraphInvariant (appendLevelGraph graph scratch new (nodeMetadata graph new) handle).
Proof.
  intros [Sized [Closed Equations]] Children; split.
  - now apply append_level_graph_sized.
  - split; [now apply append_level_graph_closed|now apply append_level_metadata].
Qed.
Print Assumptions append_level_graph_invariant.
End AguaLArenaLevelMetadataPreservation.
