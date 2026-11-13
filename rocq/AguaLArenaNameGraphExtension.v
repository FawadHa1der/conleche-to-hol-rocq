(** Appending name rows preserves exact existing views. Unlike level
    metadata, name readback needs no derived-column size restriction. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaNameGraph.
Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaNameGraph.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNameGraphExtension.
Definition NodesExtend A I D (before after:table A I D) := forall i a,
  nth_error (nodes before) i=Some a -> nth_error (nodes after) i=Some a.
Lemma nodes_extend_refl A I D tb : NodesExtend A I D tb tb.
Proof. intros i a H; exact H. Qed.
Lemma nodes_extend_push A I D tb eq key dd handle : NodesExtend A I D tb (push eq tb key dd handle).
Proof.
  intros i a At; cbn [push nodes]; rewrite nth_error_app1; [exact At|].
  apply nth_error_Some; rewrite At; discriminate.
Qed.
Record NameRowsExtend before after : Prop := {
  anon_rows_extend : NodesExtend unit (handle NameKind) word (anonRows before) (anonRows after);
  str_rows_extend : NodesExtend (word*list nat) (handle NameKind) word (strRows before) (strRows after);
  num_rows_extend : NodesExtend (word*word) (handle NameKind) word (numRows before) (numRows after)
}.
Definition NameGraphExtend before after := nameScratchOpen after=nameScratchOpen before /\
  NameRowsExtend (persistentNames before) (persistentNames after) /\
  NameRowsExtend (scratchNames before) (scratchNames after).
Definition NameViewsExtend before after := forall h node,nameView before h=Some node -> nameView after h=Some node.
Local Opaque U W.
Theorem name_node_extend before after g i node : NameRowsExtend before after ->
  nameNodeAt before g i=Some node -> nameNodeAt after g i=Some node.
Proof.
  intros Ext View; unfold nameNodeAt in *; destruct (g =? 0).
  - destruct (nth_error (nodes (anonRows before)) i) as [a|] eqn:Row; [|discriminate].
    rewrite (anon_rows_extend before after Ext i a Row); exact View.
  - destruct (g =? 1).
    + destruct (nth_error (nodes (strRows before)) i) as [a|] eqn:Row; [|discriminate].
      rewrite (str_rows_extend before after Ext i a Row); exact View.
    + destruct (g =? 2); [|discriminate].
      destruct (nth_error (nodes (numRows before)) i) as [a|] eqn:Row; [|discriminate].
      rewrite (num_rows_extend before after Ext i a Row); exact View.
Qed.
Theorem name_graph_views_extend before after : NameGraphExtend before after -> NameViewsExtend before after.
Proof.
  intros [Open [P S]] h node View; unfold nameView in *; rewrite Open.
  destruct (U h <? hmodulus); [|discriminate].
  destruct (negb (isWide (@decode NameKind h)) &&
    ((tier (@decode NameKind h) =? 0) || nameScratchOpen before)); [|discriminate].
  unfold nameRowsAt in *; destruct (tier (@decode NameKind h) =? 0).
  - eapply name_node_extend; [exact P|exact View].
  - eapply name_node_extend; [exact S|exact View].
Qed.
Lemma name_rows_extend_refl rows : NameRowsExtend rows rows.
Proof. constructor; apply nodes_extend_refl. Qed.
Print Assumptions name_graph_views_extend.
End AguaLArenaNameGraphExtension.
