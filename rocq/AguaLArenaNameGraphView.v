(** The finite graph's views reduce to the exact constructor rows at their
    canonical narrow handles. No decoder or row lookup is postulated. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaHandleWords
  AguaLArenaTable AguaLArenaColumns AguaLArenaNameGraph.
Import X64Words AguaLArenaHandle AguaLArenaHandleWords
  AguaLArenaTable AguaLArenaColumns AguaLArenaNameGraph.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNameGraphView.
Local Opaque U W.
Theorem name_view_narrow graph g t i : U g<16 -> U t<2 -> U i<67108864 ->
  ((U t =? 0) || nameScratchOpen graph)=true ->
  nameView graph (narrowWord g t i)=
    nameNodeAt (nameRowsAt graph (U t)) (U g) (Z.to_nat (U i)).
Proof.
  intros G T I Open; unfold nameView.
  rewrite (proj2 (Z.ltb_lt _ _) (narrow_word_fit g t i G T I)).
  destruct (decoded_narrow_fields NameKind g t i G T I) as [Wide [Tag [Tier Index]]].
  rewrite Wide,Tag,Tier,Index; cbn [negb andb]; now rewrite Open.
Qed.
Theorem name_view_fit graph h node : nameView graph h=Some node -> U h<hmodulus.
Proof.
  unfold nameView; destruct (U h <? hmodulus) eqn:F; [intros; now apply Z.ltb_lt|discriminate].
Qed.
Lemma empty_node_at g i : nameNodeAt emptyNameTables g i=None.
Proof.
  unfold nameNodeAt; cbn [emptyNameTables anonRows strRows numRows empty nodes].
  rewrite !nth_error_nil; repeat destruct (g =? _); reflexivity.
Qed.
Theorem empty_name_view h : nameView emptyNameGraph h=None.
Proof.
  unfold nameView; destruct (U h <? hmodulus); [|reflexivity].
  destruct (negb (isWide (@decode NameKind h)) &&
    ((tier (@decode NameKind h) =? 0) || nameScratchOpen emptyNameGraph)); [|reflexivity].
  unfold nameRowsAt; destruct (tier (@decode NameKind h) =? 0); apply empty_node_at.
Qed.
Print Assumptions name_view_narrow.
Print Assumptions empty_name_view.
End AguaLArenaNameGraphView.
