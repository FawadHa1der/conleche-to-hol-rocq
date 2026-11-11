(** Closure of finite level graphs refers only to actual child views.
    It is established for empty graphs and maintained by every append with
    already-present children; no recursive denotation is assumed. *)
From ConLeche Require Import X64Words AguaLArenaLevelGraph AguaLArenaLevelGraphView
  AguaLArenaLevelGraphExtension AguaLArenaLevelGraphAppend AguaLArenaLevelGraphAppendCases.
Import X64Words AguaLArenaLevelGraph AguaLArenaLevelGraphView
  AguaLArenaLevelGraphExtension AguaLArenaLevelGraphAppend AguaLArenaLevelGraphAppendCases.
Unset Implicit Arguments.
Module AguaLArenaLevelGraphClosed.
Definition LevelPresent graph h := exists node d,levelView graph h=Some (node,d).
Definition NodeChildrenPresent graph node := match node with
| NodeSucc u=>LevelPresent graph u
| NodeMax u v | NodeIMax u v=>LevelPresent graph u /\ LevelPresent graph v
| _=>True end.
Definition LevelGraphClosed graph := forall h node d,levelView graph h=Some (node,d) ->
  NodeChildrenPresent graph node.
Local Opaque U W levelView.
Theorem level_present_extend before after h : LevelViewsExtend before after ->
  LevelPresent before h -> LevelPresent after h.
Proof. intros Ext [node [d V]]; exists node,d; now apply Ext. Qed.
Theorem node_children_extend before after node : LevelViewsExtend before after ->
  NodeChildrenPresent before node -> NodeChildrenPresent after node.
Proof.
  intros Ext; destruct node; cbn [NodeChildrenPresent].
  - intros Trivial; exact Trivial.
  - now apply level_present_extend.
  - intros [A B]; split; eapply level_present_extend; eassumption.
  - intros [A B]; split; eapply level_present_extend; eassumption.
  - intros Trivial; exact Trivial.
Qed.
Theorem empty_level_graph_closed : LevelGraphClosed emptyLevelGraph.
Proof. intros h node d V; rewrite empty_level_view in V; discriminate. Qed.
Theorem append_level_graph_closed graph scratch new dd handle :
  LevelGraphSized graph -> LevelGraphClosed graph -> NodeChildrenPresent graph new ->
  LevelGraphClosed (appendLevelGraph graph scratch new dd handle).
Proof.
  intros Sized Closed Children h node d View.
  pose proof (level_graph_views_extend graph _
    (append_level_graph_extend graph scratch new dd handle Sized)) as Ext.
  apply (node_children_extend graph _ node Ext).
  destruct (level_graph_append_cases graph scratch new dd handle h node d Sized View) as [Old|[Same Meta]].
  - exact (Closed h node d Old).
  - now subst node.
Qed.
Print Assumptions append_level_graph_closed.
End AguaLArenaLevelGraphClosed.
