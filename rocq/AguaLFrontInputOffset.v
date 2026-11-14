(** Natural cursor offsets are exact when their explicit word bounds hold. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLFrontByteIn AguaLArenaHandleBitOps AguaLFrontInputList.
Import X64Words AguaLFrontByteIn AguaLArenaHandleBitOps AguaLFrontInputList.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInputOffset.
Local Opaque word byte U W add.
Lemma front_index_add i delta : Z.of_nat i<wordModulus -> Z.of_nat delta<wordModulus ->
 add (W(Z.of_nat i))(W(Z.of_nat delta))=W(Z.of_nat(i+delta)).
Proof.
 intros I D;apply U_injective;rewrite add_unsigned;
 rewrite (word_constant_value (Z.of_nat i)),(word_constant_value (Z.of_nat delta)) by lia;
 rewrite U_W,Nat2Z.inj_add;reflexivity.
Qed.
Lemma front_input_offset m ending index delta : Z.of_nat ending<wordModulus ->
 Z.of_nat(index+delta)<wordModulus ->
 U(frontByteAt m (W(Z.of_nat ending))(add(W(Z.of_nat index))(W(Z.of_nat delta))))=
 Z.of_nat(nth (index+delta) (firstn ending (frontInput m)) 0%nat).
Proof.
 intros End Index;rewrite Nat2Z.inj_add in Index.
 rewrite front_index_add by lia;apply front_input_word;lia.
Qed.
Print Assumptions front_input_offset.
End AguaLFrontInputOffset.
