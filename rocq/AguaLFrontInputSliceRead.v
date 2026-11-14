(** Concrete indexed reads agree with the source-bounded remaining input,
    including at the exact cursor produced by the actual plain-run scan. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontInputSlice.
Import X64Words AguaL AguaLFrontInputList AguaLFrontInputSlice.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInputSliceRead.
Local Opaque word byte U W B UB.
Theorem front_remaining_at m ending index n : (n<List.length(frontRemaining m ending index))%nat ->
  nth n(frontRemaining m ending index)0%nat=Z.to_nat(UB(getD(B 0)(bytes m 243)(U index+Z.of_nat n))).
Proof.
  unfold frontRemaining;intro Inside;rewrite length_skipn,length_firstn in Inside.
  assert(Before:(Z.to_nat(U index)+n<Z.to_nat(U ending))%nat).
  { pose proof(Nat.le_min_l(Z.to_nat(U ending))(List.length(frontInput m)));lia. }
  rewrite nth_skipn,nth_firstn,(proj2(Nat.ltb_lt _ _)Before).
  apply Nat2Z.inj;rewrite front_input_nth,Z2Nat.id by apply(UB_range _).
  rewrite Nat2Z.inj_add,Z2Nat.id by apply(U_range _);reflexivity.
Qed.
Lemma front_remaining_done m ending : frontRemaining m ending ending=nil.
Proof.
  unfold frontRemaining;apply length_zero_iff_nil;rewrite length_skipn,length_firstn.
  pose proof(Nat.le_min_l(Z.to_nat(U ending))(List.length(frontInput m)));lia.
Qed.
Print Assumptions front_remaining_at.
End AguaLFrontInputSliceRead.
