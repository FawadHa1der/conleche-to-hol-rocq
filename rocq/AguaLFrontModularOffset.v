(** Composition of natural-number modular cursor offsets. *)
From Stdlib Require Import Arith.PeanoNat micromega.Lia.
Unset Implicit Arguments.
Module AguaLFrontModularOffset.
Lemma modular_add n m width : 0<width ->
 ((n mod width)+m)mod width=(n+m)mod width.
Proof.
 intro Width;rewrite (Nat.add_mod(n mod width)m width),(Nat.add_mod n m width),Nat.mod_mod by lia;reflexivity.
Qed.
Lemma modular_offset index a b width : 0<width ->
 ((index+a)mod width+b)mod width=(index+(a+b))mod width.
Proof. intro Width;rewrite modular_add by exact Width;f_equal;lia. Qed.
Print Assumptions modular_offset.
End AguaLFrontModularOffset.
