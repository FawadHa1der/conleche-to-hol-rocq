(** Recover the original node index from a live or marked slot, with all
    unsigned bounds and mark cancellation derived explicitly. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaSlots AguaLArenaGrowthValues.
Import X64Words AguaLArenaSlots AguaLArenaGrowthValues.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowthNodeValues.
Local Opaque U W add sub.
Theorem live_node_index bt c v : U bt+U c+1<halfModulus -> U bt<U v -> U v<=U bt+U c ->
  U (sub (sub v bt) (W 1))<U c /\ nodeWord bt (sub (sub v bt) (W 1))=v.
Proof.
  intros Bound Live Count; pose proof (U_range v); pose proof (U_range bt).
  assert (First:U (sub v bt)=U v-U bt) by (rewrite sub_unsigned,Z.mod_small; lia).
  assert (Second:U (sub (sub v bt) (W 1))=U v-U bt-1).
  { rewrite sub_unsigned,First,one_unsigned,Z.mod_small; lia. }
  assert (Index:U (sub (sub v bt) (W 1))<U c) by (rewrite Second; lia).
  split; [exact Index|]; apply U_injective; rewrite (node_word_value bt c _ Bound Index),Second; lia.
Qed.
Theorem unmark_restore v : halfModulus<=U v -> add (sub v markWord) markWord=v.
Proof.
  intro Marked; apply U_injective; rewrite marked_value,unmarked_value by
    (try exact Marked; rewrite unmarked_value by exact Marked; pose proof (U_range v); unfold wordModulus,halfModulus in *; lia); lia.
Qed.
Theorem marked_node_injective bt c x y : U bt+U c+1<halfModulus -> U x<U c -> U y<U c ->
  add (nodeWord bt x) markWord=add (nodeWord bt y) markWord -> x=y.
Proof.
  intros Bound X Y Same; apply (f_equal U) in Same.
  rewrite (marked_value (nodeWord bt x) (proj2 (node_word_live bt c x Bound X))),
    (marked_value (nodeWord bt y) (proj2 (node_word_live bt c y Bound Y))) in Same.
  rewrite (node_word_value bt c x Bound X),(node_word_value bt c y Bound Y) in Same; apply U_injective; lia.
Qed.
Print Assumptions live_node_index.
End AguaLArenaGrowthNodeValues.
