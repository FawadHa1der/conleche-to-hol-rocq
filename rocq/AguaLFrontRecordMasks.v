(** Exact finite-word/natural correspondence for the real five-bit object
    masks. This covers duplicate tests, required fields and seen-bit updates. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaLArenaHandleBitOps.
Import ListNotations X64Words X64CompilerBin AguaLArenaHandleBitOps.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontRecordMasks.
Lemma nat_testbit a n:Z.testbit(Z.of_nat a)(Z.of_nat n)=Nat.testbit a n.
Proof.
 rewrite Z.testbit_eqb by lia;rewrite Nat.testbit_eqb.
 pose proof(Nat2Z.inj_pow 2 n)as Pow;change(Z.of_nat(2^n)=2^Z.of_nat n)in Pow.
 rewrite <-Pow,<-(Nat2Z.inj_div a (2^n)).
 pose proof(Nat2Z.inj_mod (a/2^n) 2)as Mod;change(Z.of_nat((a/2^n)mod 2)=Z.of_nat(a/2^n)mod 2)in Mod.
 rewrite <-Mod.
 change 1 with(Z.of_nat 1)at 1.
 destruct(Z.of_nat((a/2^n)mod 2)=?Z.of_nat 1)eqn:Z;
 destruct(Nat.eqb((a/2^n)mod 2)1)eqn:N;try reflexivity;
 apply Z.eqb_eq in Z||apply Z.eqb_neq in Z;apply Nat.eqb_eq in N||apply Nat.eqb_neq in N;lia.
Qed.
Lemma nat_land a b:Z.land(Z.of_nat a)(Z.of_nat b)=Z.of_nat(Nat.land a b).
Proof.
 apply Z.bits_inj';intros bit Nonnegative;replace bit with(Z.of_nat(Z.to_nat bit))by(rewrite Z2Nat.id;lia).
 rewrite Z.land_spec,!nat_testbit,Nat.land_spec;reflexivity.
Qed.
Lemma nat_lor a b:Z.lor(Z.of_nat a)(Z.of_nat b)=Z.of_nat(Nat.lor a b).
Proof.
 apply Z.bits_inj';intros bit Nonnegative;replace bit with(Z.of_nat(Z.to_nat bit))by(rewrite Z2Nat.id;lia).
 rewrite Z.lor_spec,!nat_testbit,Nat.lor_spec;reflexivity.
Qed.
Lemma mask_log2 a:(a<32)%nat ->(Nat.log2 a<5)%nat.
Proof.
 destruct a as[|a];[cbn;lia|].
 intro Bound;apply(proj1(Nat.log2_lt_pow2(Datatypes.S a)5 ltac:(lia)));exact Bound.
Qed.
Lemma mask_lor a b:(a<32)%nat ->(b<32)%nat ->(Nat.lor a b<32)%nat.
Proof.
 intros A B;destruct(Nat.eq_dec(Nat.lor a b)0)as[Zero|Nonzero];[lia|].
 apply(proj2(Nat.log2_lt_pow2(Nat.lor a b)5 ltac:(lia))).
 rewrite Nat.log2_lor;pose proof(mask_log2 a A);pose proof(mask_log2 b B);lia.
Qed.
Lemma mask_land a b:(a<32)%nat ->(Nat.land a b<32)%nat.
Proof. intro Bound;pose proof(Nat.land_le_l a b);lia. Qed.
Local Opaque word U W.
Theorem mask_and_word a b:(a<32)%nat ->(b<32)%nat ->
 evalBin BAnd(W(Z.of_nat a))(W(Z.of_nat b))=W(Z.of_nat(Nat.land a b)).
Proof.
 intros A B;cbn[evalBin];rewrite !word_constant_value by(unfold wordModulus;lia);rewrite nat_land;reflexivity.
Qed.
Theorem mask_or_word a b:(a<32)%nat ->(b<32)%nat ->
 evalBin BOr(W(Z.of_nat a))(W(Z.of_nat b))=W(Z.of_nat(Nat.lor a b)).
Proof.
 intros A B;cbn[evalBin];rewrite !word_constant_value by(unfold wordModulus;lia);rewrite nat_lor;reflexivity.
Qed.
Lemma mask_word_eq a b:(a<32)%nat ->(b<32)%nat ->
 eqb(W(Z.of_nat a))(W(Z.of_nat b))=Nat.eqb a b.
Proof.
 intros A B;unfold eqb;rewrite !word_constant_value by(unfold wordModulus;lia).
 destruct(Z.of_nat a=?Z.of_nat b)eqn:Z;destruct(Nat.eqb a b)eqn:N;try reflexivity;
 apply Z.eqb_eq in Z||apply Z.eqb_neq in Z;apply Nat.eqb_eq in N||apply Nat.eqb_neq in N;lia.
Qed.
End AguaLFrontRecordMasks.
Print Assumptions AguaLFrontRecordMasks.mask_and_word.
Print Assumptions AguaLFrontRecordMasks.mask_or_word.
