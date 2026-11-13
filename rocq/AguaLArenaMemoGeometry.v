(** Four-word memo slots remain separated under the real 64-bit arithmetic.
    Field residues distinguish value writes even from wrapped slot indices. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL.
Import X64Words AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoGeometry.
Definition memoAddress slot field := add (mul slot (W 4)) (W field).
Lemma four_divides_word : (4|wordModulus).
Proof. exists 4611686018427387904;reflexivity. Qed.
Local Opaque U W.
Theorem memo_field_residue slot field : 0<=field<4 -> U (memoAddress slot field) mod 4=field.
Proof.
  intro Field;unfold memoAddress;rewrite add_unsigned,Z.mod_mod_divide by exact four_divides_word.
  rewrite Z.add_mod by lia;rewrite mul_unsigned;change (U (W 4)) with 4.
  rewrite Z.mod_mod_divide by exact four_divides_word;rewrite Z.mod_mul by lia.
  rewrite U_W,(Z.mod_small field wordModulus) by (unfold wordModulus;lia).
  rewrite (Z.mod_small field 4) by lia;rewrite Z.add_0_l;apply Z.mod_small;lia.
Qed.
Theorem memo_value_not_field slot other field : 0<=field<3 -> memoAddress slot 3<>memoAddress other field.
Proof.
  intros Field Equal;apply (f_equal (fun w=>U w mod 4)) in Equal.
  rewrite !memo_field_residue in Equal by lia;lia.
Qed.
Theorem memo_value_not_header slot field : 0<=field<3 -> memoAddress slot 3<>W field.
Proof.
  intros Field Equal;apply (f_equal (fun w=>U w mod 4)) in Equal.
  rewrite memo_field_residue in Equal by lia;rewrite U_W,(Z.mod_small field wordModulus),(Z.mod_small field 4) in Equal by (unfold wordModulus;lia);lia.
Qed.
Theorem memo_address_unsigned slot field : U slot<4611686018427387904 -> 0<=field<4 ->
  U (memoAddress slot field)=4*U slot+field.
Proof.
  intros Slot Field;pose proof (U_range slot) as Range.
  unfold memoAddress;rewrite add_unsigned,mul_unsigned;change (U (W 4)) with 4.
  rewrite U_W,(Z.mod_small field wordModulus),(Z.mod_small (U slot*4) wordModulus) by (unfold wordModulus;lia).
  rewrite Z.mod_small;unfold wordModulus;lia.
Qed.
Theorem memo_value_injective a b : U a<4611686018427387904 -> U b<4611686018427387904 ->
  memoAddress a 3=memoAddress b 3 -> a=b.
Proof.
  intros A B Equal;apply (f_equal U) in Equal;rewrite !memo_address_unsigned in Equal by lia;apply U_injective;lia.
Qed.
Print Assumptions memo_value_not_field.
Print Assumptions memo_value_injective.
End AguaLArenaMemoGeometry.
