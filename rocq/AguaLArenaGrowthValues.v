(** Finite-width marked/unmarked node arithmetic used by the growth
    invariant. The live-generation bound rules out every relevant wrap. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaSlots AguaLArenaGrowUpStep.
Import X64Words AguaLArenaSlots AguaLArenaGrowUpStep.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowthValues.
Definition nodeWord bt x := add (add bt x) (W 1).
Definition markWord := W 9223372036854775808.
Definition LiveU bt v := U bt<U v /\ U v<halfModulus.
Local Opaque U W add sub.
Theorem marked_value v : U v<halfModulus -> U (add v markWord)=U v+halfModulus.
Proof.
  intro Small; unfold markWord; rewrite add_unsigned,mark_unsigned,Z.mod_small;
    pose proof (U_range v); unfold wordModulus,halfModulus in *; lia.
Qed.
Theorem unmarked_value v : halfModulus<=U v -> U (sub v markWord)=U v-halfModulus.
Proof.
  intro Marked; unfold markWord; rewrite sub_unsigned,mark_unsigned,Z.mod_small;
    pose proof (U_range v); unfold wordModulus,halfModulus in *; lia.
Qed.
Theorem node_word_value bt c x : U bt+U c+1<halfModulus -> U x<U c -> U (nodeWord bt x)=U bt+U x+1.
Proof.
  intros Bound Index; pose proof (U_range bt); pose proof (U_range c); pose proof (U_range x).
  assert (Sum:U (add bt x)=U bt+U x).
  { rewrite add_unsigned,Z.mod_small; unfold wordModulus,halfModulus in *; lia. }
  unfold nodeWord; rewrite add_unsigned,Sum,one_unsigned,Z.mod_small; unfold wordModulus,halfModulus in *; lia.
Qed.
Theorem node_word_live bt c x : U bt+U c+1<halfModulus -> U x<U c -> LiveU bt (nodeWord bt x).
Proof. intros Bound Index; unfold LiveU; rewrite (node_word_value bt c x Bound Index); pose proof (U_range x); lia. Qed.
Theorem node_word_injective bt c x y : U bt+U c+1<halfModulus -> U x<U c -> U y<U c ->
  nodeWord bt x=nodeWord bt y -> x=y.
Proof.
  intros Bound X Y Same; apply (f_equal U) in Same; rewrite (node_word_value bt c x Bound X),
    (node_word_value bt c y Bound Y) in Same; apply U_injective; lia.
Qed.
Theorem node_word_marked bt c x : U bt+U c+1<halfModulus -> U x<U c ->
  halfModulus<=U (add (nodeWord bt x) markWord).
Proof.
  intros Bound Index; rewrite marked_value by exact (proj2 (node_word_live bt c x Bound Index));
    pose proof (U_range (nodeWord bt x)); lia.
Qed.
Theorem node_word_decode bt c x : U bt+U c+1<halfModulus -> U x<U c ->
  slotDecode (nodeWord bt x) bt=add x (W 1).
Proof.
  intros Bound Index; unfold slotDecode; rewrite (proj2 (Z.leb_gt _ _) (proj1 (node_word_live bt c x Bound Index))).
  apply U_injective; rewrite sub_unsigned,(node_word_value bt c x Bound Index),add_unsigned,one_unsigned.
  replace (U bt+U x+1-U bt) with (U x+1) by ring; reflexivity.
Qed.
Print Assumptions node_word_marked.
End AguaLArenaGrowthValues.
