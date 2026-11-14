(** Exact physical-input indexing for arbitrary modular cursors.  This avoids
    any extra lookahead-room assumption; the bound is only on the input end. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaPoolReadback AguaLFrontByteIn AguaLFrontInputList.
Import X64Words AguaLArenaPoolReadback AguaLFrontByteIn AguaLFrontInputList.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInputModular.
Definition wordWidthNat := Z.to_nat wordModulus.
Lemma word_width_unsigned : Z.of_nat wordWidthNat=wordModulus.
Proof. unfold wordWidthNat;rewrite Z2Nat.id;unfold wordModulus;lia. Qed.
Lemma word_width_positive : (0<wordWidthNat)%nat.
Proof. pose proof word_width_unsigned;unfold wordModulus in *;lia. Qed.
Local Opaque word U W add wordWidthNat.
Lemma word_natural_mod index : W(Z.of_nat index)=W(Z.of_nat(index mod wordWidthNat)).
Proof.
 apply U_injective;rewrite !U_W,Nat2Z.inj_mod,word_width_unsigned,Z.mod_mod by (unfold wordModulus;lia);reflexivity.
Qed.
Theorem front_input_modular m ending index : Z.of_nat ending<wordModulus ->
 U(frontByteAt m(W(Z.of_nat ending))(W(Z.of_nat index)))=
 Z.of_nat(nth(index mod wordWidthNat)(firstn ending(frontInput m))0%nat).
Proof.
 intro End;rewrite(word_natural_mod index);apply front_input_word;[exact End|].
 pose proof(Nat.mod_upper_bound index wordWidthNat ltac:(pose proof word_width_positive;lia)).
 rewrite <-word_width_unsigned;lia.
Qed.
Theorem front_input_modular_offset m ending index offset : Z.of_nat ending<wordModulus ->
 U(frontByteAt m(W(Z.of_nat ending))(add(W(Z.of_nat index))(W(Z.of_nat offset))))=
 Z.of_nat(nth((index+offset)mod wordWidthNat)(firstn ending(frontInput m))0%nat).
Proof.
 intro End;rewrite add_word_constants,<-Nat2Z.inj_add;apply front_input_modular;exact End.
Qed.
Print Assumptions front_input_modular_offset.
End AguaLFrontInputModular.
