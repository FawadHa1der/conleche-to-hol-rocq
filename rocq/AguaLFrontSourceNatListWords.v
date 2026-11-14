(** Word/natural comparisons needed by the list counter invariant. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLArenaPoolReadback
 AguaLFrontInputList AguaLFrontKeyWords AguaLFrontSourceKeyInput AguaLFrontSourceNumEnd
 AguaLFrontSourceNatListModel Scan ScanCursor.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLArenaPoolReadback
 AguaLFrontInputList AguaLFrontKeyWords AguaLFrontSourceKeyInput AguaLFrontSourceNumEnd AguaLFrontSourceNatListModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceNatListWords.
Local Opaque word byte U W B UB add.
Lemma natural_words_eq i j:Z.of_nat i<wordModulus ->Z.of_nat j<wordModulus ->
 eqb(W(Z.of_nat i))(W(Z.of_nat j))=Nat.eqb i j.
Proof. intros I J;unfold eqb;rewrite !word_constant_value by lia;apply natural_eqb. Qed.
Lemma want_word_zero want:eqb(wantWord want)(W 0)=negb want.
Proof. destruct want;reflexivity. Qed.
Lemma want_word_nonzero want:negb(eqb(wantWord want)(W 0))=want.
Proof. rewrite want_word_zero;apply negb_involutive. Qed.
Lemma natural_increment count:add(W(Z.of_nat count))(W 1)=W(Z.of_nat(Datatypes.S count)).
Proof. rewrite add_word_constants;f_equal;lia. Qed.
Lemma natural_byte_word m i:Z.of_nat i<wordModulus ->
 W(UB(getD(B 0)(bytes m 243)(U(W(Z.of_nat i)))))=W(Z.of_nat(ScanCursor.byteAt(frontInput m)i)).
Proof.
 intro I;rewrite word_constant_value by lia;f_equal;unfold ScanCursor.byteAt;symmetry;apply front_input_nth.
Qed.
Lemma natural_byte_bound m i:Z.of_nat(ScanCursor.byteAt(frontInput m)i)<wordModulus.
Proof.
 unfold ScanCursor.byteAt;rewrite front_input_nth;pose proof(UB_range(getD(B 0)(bytes m 243)(Z.of_nat i)));
 unfold wordModulus;lia.
Qed.
Lemma natural_leb i j:(Z.of_nat i<=?Z.of_nat j)=Nat.leb i j.
Proof.
 destruct(Z.of_nat i<=?Z.of_nat j)eqn:Z,(Nat.leb i j)eqn:N;try reflexivity;
 apply Z.leb_le in Z||apply Z.leb_gt in Z;apply Nat.leb_le in N||apply Nat.leb_gt in N;lia.
Qed.
End AguaLFrontSourceNatListWords.
