(** Exact natural/word mask correspondence for all declaration schemas.
    The largest emitted mask is eleven bits, including mutual recursors. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaLArenaHandleBitOps AguaLFrontRecordMasks.
Import X64Words X64CompilerBin AguaLArenaHandleBitOps AguaLFrontRecordMasks.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclarationMasks.
Lemma declaration_log2 a:(a<2048)%nat->(Nat.log2 a<11)%nat.
Proof.
 destruct a as[|a];[cbn;lia|];intro Bound;apply(proj1(Nat.log2_lt_pow2(Datatypes.S a)11 ltac:(lia)));exact Bound.
Qed.
Lemma declaration_lor a b:(a<2048)%nat->(b<2048)%nat->(Nat.lor a b<2048)%nat.
Proof.
 intros A B;destruct(Nat.eq_dec(Nat.lor a b)0)as[Zero|Nonzero];[lia|].
 apply(proj2(Nat.log2_lt_pow2(Nat.lor a b)11 ltac:(lia))).
 rewrite Nat.log2_lor;pose proof(declaration_log2 a A);pose proof(declaration_log2 b B);lia.
Qed.
Lemma declaration_land a b:(a<2048)%nat->(Nat.land a b<2048)%nat.
Proof. intro Bound;pose proof(Nat.land_le_l a b);lia. Qed.
Local Opaque word U W.
Theorem declaration_and_word a b:(a<2048)%nat->(b<2048)%nat->
 evalBin BAnd(W(Z.of_nat a))(W(Z.of_nat b))=W(Z.of_nat(Nat.land a b)).
Proof.
 intros A B;cbn[evalBin];rewrite !word_constant_value by(unfold wordModulus;lia);rewrite nat_land;reflexivity.
Qed.
Theorem declaration_or_word a b:(a<2048)%nat->(b<2048)%nat->
 evalBin BOr(W(Z.of_nat a))(W(Z.of_nat b))=W(Z.of_nat(Nat.lor a b)).
Proof.
 intros A B;cbn[evalBin];rewrite !word_constant_value by(unfold wordModulus;lia);rewrite nat_lor;reflexivity.
Qed.
Lemma declaration_word_eq a b:(a<2048)%nat->(b<2048)%nat->
 eqb(W(Z.of_nat a))(W(Z.of_nat b))=Nat.eqb a b.
Proof.
 intros A B;unfold eqb;rewrite !word_constant_value by(unfold wordModulus;lia).
 destruct(Z.of_nat a=?Z.of_nat b)eqn:Z;destruct(Nat.eqb a b)eqn:N;try reflexivity;
 apply Z.eqb_eq in Z||apply Z.eqb_neq in Z;apply Nat.eqb_eq in N||apply Nat.eqb_neq in N;lia.
Qed.
End AguaLFrontDeclarationMasks.
Print Assumptions AguaLFrontDeclarationMasks.declaration_or_word.
