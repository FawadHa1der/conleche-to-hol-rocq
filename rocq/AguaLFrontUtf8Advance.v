(** Exact source-window suffix after a nonwrapping decoded-byte advance. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputSlice.
Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputSlice.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUtf8Advance.
Local Opaque word byte U W add sub.
Lemma utf8_advance_unsigned index n : 0<=n -> U index+n<wordModulus -> U(add index(W n))=U index+n.
Proof.
  intros N Fits;rewrite add_unsigned,word_constant_value by(pose proof(U_range index);lia).
  apply Z.mod_small;pose proof(U_range index);lia.
Qed.
Theorem front_remaining_advance m ending index n : 0<=n -> U index+n<wordModulus ->
  frontRemaining m ending(add index(W n))=skipn(Z.to_nat n)(frontRemaining m ending index).
Proof.
  intros N Fits;unfold frontRemaining;rewrite utf8_advance_unsigned by assumption.
  rewrite Z2Nat.inj_add by(pose proof(U_range index);lia);rewrite skipn_skipn;f_equal;lia.
Qed.
Lemma utf8_size_nonzero n : (1<=n<=4)%nat -> eqb(W(Z.of_nat n))(W 0)=false.
Proof.
  intro N;unfold eqb;rewrite !word_constant_value by(unfold wordModulus;lia);apply Z.eqb_neq;lia.
Qed.
Print Assumptions front_remaining_advance.
End AguaLFrontUtf8Advance.
