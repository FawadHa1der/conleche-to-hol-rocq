(** The finite graph's views reduce to the exact constructor rows at their
    canonical narrow handles. No decoder or row lookup is postulated. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaHandleWords
  AguaLArenaTable AguaLArenaColumns AguaLArenaLevelGraph.
Import X64Words AguaLArenaHandle AguaLArenaHandleWords
  AguaLArenaTable AguaLArenaColumns AguaLArenaLevelGraph.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLevelGraphView.
Local Opaque U W.
Theorem level_view_narrow graph g t i : U g<16 -> U t<2 -> U i<67108864 ->
  ((U t =? 0) || levelScratchOpen graph)=true ->
  levelView graph (narrowWord g t i)=
    levelNodeAt (levelRowsAt graph (U t)) (U g) (Z.to_nat (U i)).
Proof.
  intros G T I Open; unfold levelView.
  rewrite (proj2 (Z.ltb_lt _ _) (narrow_word_fit g t i G T I)).
  destruct (decoded_narrow_fields LevelKind g t i G T I) as [Wide [Tag [Tier Index]]].
  rewrite Wide,Tag,Tier,Index; cbn [negb andb]; now rewrite Open.
Qed.
Theorem level_view_fit graph h node d : levelView graph h=Some (node,d) -> U h<hmodulus.
Proof.
  unfold levelView; destruct (U h <? hmodulus) eqn:F; [intros; now apply Z.ltb_lt|discriminate].
Qed.
Lemma empty_node_at g i : levelNodeAt emptyLevelTables g i=None.
Proof.
  unfold levelNodeAt; cbn [emptyLevelTables zeroRows succRows maxRows imaxRows paramRows empty nodes].
  rewrite !nth_error_nil; repeat destruct (g =? _); reflexivity.
Qed.
Theorem empty_level_view h : levelView emptyLevelGraph h=None.
Proof.
  unfold levelView; destruct (U h <? hmodulus); [|reflexivity].
  destruct (negb (isWide (@decode LevelKind h)) &&
    ((tier (@decode LevelKind h) =? 0) || levelScratchOpen emptyLevelGraph)); [|reflexivity].
  unfold levelRowsAt; destruct (tier (@decode LevelKind h) =? 0); apply empty_node_at.
Qed.
Print Assumptions level_view_narrow.
Print Assumptions empty_level_view.
End AguaLArenaLevelGraphView.
