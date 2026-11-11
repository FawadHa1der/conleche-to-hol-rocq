(** The actual packed handle of an appended row reads the new constructor.
    Scratch visibility and the finite narrow-handle bound stay explicit. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaHandleWords
  AguaLArenaLevelGraph AguaLArenaLevelGraphView AguaLArenaLevelGraphAppend
  AguaLArenaLevelNodeAppendCases AguaLArenaLevelFreshRows.
Import X64Words AguaLArenaHandle AguaLArenaHandleWords AguaLArenaLevelGraph
  AguaLArenaLevelGraphView AguaLArenaLevelGraphAppend AguaLArenaLevelNodeAppendCases AguaLArenaLevelFreshRows.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLevelFreshView.
Definition levelTierWord (scratch:bool) := if scratch then W 1 else W 0.
Definition levelSelectedRows graph (scratch:bool) := if scratch then scratchLevels graph else persistentLevels graph.
Definition freshLevelWord node scratch i := narrowWord (W (levelNodeTag node)) (levelTierWord scratch) i.
Lemma level_tag_unsigned node : U (W (levelNodeTag node))=levelNodeTag node.
Proof. destruct node; reflexivity. Qed.
Lemma level_tag_small node : U (W (levelNodeTag node))<16.
Proof. destruct node; reflexivity. Qed.
Local Opaque U W.
Theorem append_level_fresh graph scratch node dd h i :
  LevelGraphSized graph -> U i=Z.of_nat (levelNodeCount (levelSelectedRows graph scratch) node) ->
  U i<67108864 -> (scratch=true -> levelScratchOpen graph=true) ->
  levelView (appendLevelGraph graph scratch node dd h) (freshLevelWord node scratch i)=
    Some (node,nodeStoredMetadata node dd).
Proof.
  intros [P S] Count Bound Open; unfold freshLevelWord; destruct scratch.
  - rewrite level_view_narrow by (try apply level_tag_small; try exact Bound; try reflexivity;
      change (levelScratchOpen graph=true); exact (Open eq_refl)).
    rewrite level_tag_unsigned.
    change (levelNodeAt (pushLevelRows (scratchLevels graph) node dd h) (levelNodeTag node) (Z.to_nat (U i))=Some (node,nodeStoredMetadata node dd)).
    change (U i=Z.of_nat (levelNodeCount (scratchLevels graph) node)) in Count.
    rewrite Count,Nat2Z.id; apply level_node_fresh; exact S.
  - rewrite level_view_narrow by (try apply level_tag_small; try exact Bound; reflexivity).
    rewrite level_tag_unsigned.
    change (levelNodeAt (pushLevelRows (persistentLevels graph) node dd h) (levelNodeTag node) (Z.to_nat (U i))=Some (node,nodeStoredMetadata node dd)).
    change (U i=Z.of_nat (levelNodeCount (persistentLevels graph) node)) in Count.
    rewrite Count,Nat2Z.id; apply level_node_fresh; exact P.
Qed.
Print Assumptions append_level_fresh.
End AguaLArenaLevelFreshView.
