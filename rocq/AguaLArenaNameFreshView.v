(** Each of the actual three name table pushes exposes its newly appended
    row at the bounded narrow handle. Existing rows remain separate. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaHandleWords AguaLArenaTable
  AguaLArenaNameGraph AguaLArenaNameGraphView AguaLArenaNameGraphAppend.
Import X64Words AguaLArenaHandle AguaLArenaHandleWords AguaLArenaTable
  AguaLArenaNameGraph AguaLArenaNameGraphView AguaLArenaNameGraphAppend.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNameFreshView.
Definition nameNodeTag node : Z := match node with NodeAnon=>0 | NodeStr _ _=>1 | NodeNum _ _=>2 end.
Definition nameNodeCount rows node := match node with
| NodeAnon=>List.length (nodes (anonRows rows))
| NodeStr _ _=>List.length (nodes (strRows rows))
| NodeNum _ _=>List.length (nodes (numRows rows)) end.
Definition nameTierWord (scratch:bool) := if scratch then W 1 else W 0.
Definition nameSelectedRows graph (scratch:bool) := if scratch then scratchNames graph else persistentNames graph.
Definition freshNameWord node scratch i := narrowWord (W (nameNodeTag node)) (nameTierWord scratch) i.
Lemma name_node_fresh rows node dd h :
  nameNodeAt (pushNameRows rows node dd h) (nameNodeTag node) (nameNodeCount rows node)=Some node.
Proof.
  destruct node; cbn [nameNodeAt pushNameRows nameNodeTag nameNodeCount anonRows strRows numRows push nodes Z.eqb];
    rewrite nth_error_app2 by lia; rewrite Nat.sub_diag; reflexivity.
Qed.
Lemma name_tag_unsigned node : U (W (nameNodeTag node))=nameNodeTag node.
Proof. destruct node; reflexivity. Qed.
Lemma name_tag_small node : U (W (nameNodeTag node))<16.
Proof. destruct node; reflexivity. Qed.
Local Opaque U W.
Theorem append_name_fresh graph scratch node dd h i :
  U i=Z.of_nat (nameNodeCount (nameSelectedRows graph scratch) node) -> U i<67108864 ->
  (scratch=true -> nameScratchOpen graph=true) ->
  nameView (appendNameGraph graph scratch node dd h) (freshNameWord node scratch i)=Some node.
Proof.
  intros Count Bound Open; unfold freshNameWord; destruct scratch.
  - rewrite name_view_narrow by (try apply name_tag_small; try exact Bound; try reflexivity;
      change (nameScratchOpen graph=true); exact (Open eq_refl)).
    rewrite name_tag_unsigned.
    change (nameNodeAt (pushNameRows (scratchNames graph) node dd h) (nameNodeTag node) (Z.to_nat (U i))=Some node).
    change (U i=Z.of_nat (nameNodeCount (scratchNames graph) node)) in Count.
    rewrite Count,Nat2Z.id; apply name_node_fresh.
  - rewrite name_view_narrow by (try apply name_tag_small; try exact Bound; reflexivity).
    rewrite name_tag_unsigned.
    change (nameNodeAt (pushNameRows (persistentNames graph) node dd h) (nameNodeTag node) (Z.to_nat (U i))=Some node).
    change (U i=Z.of_nat (nameNodeCount (persistentNames graph) node)) in Count.
    rewrite Count,Nat2Z.id; apply name_node_fresh.
Qed.
Print Assumptions append_name_fresh.
End AguaLArenaNameFreshView.
