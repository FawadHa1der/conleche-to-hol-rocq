(** Efficient decimal labels over binary naturals, proved equal to the
    original nat-label computation. Actual checker paths have hundreds of
    decimal digits; their numeric values must never be expanded in unary. *)
From Stdlib Require Import Strings.String Numbers.DecimalString Numbers.DecimalNat Numbers.DecimalN Numbers.DecimalPos NArith.NArith.
From ConLeche Require Import AguaLCompileCond AguaLCompileContext.
Import AguaLCompileCond AguaLCompileContext.
Set Implicit Arguments.
Module AguaLBinaryLabels.
Lemma decimal_little_N digits : N.of_nat (DecimalNat.Unsigned.of_lu digits)=DecimalPos.Unsigned.of_lu digits.
Proof.
  induction digits; [reflexivity| | | | | | | | | | ].
  all: rewrite DecimalNat.Unsigned.of_lu_eqn,DecimalPos.Unsigned.of_lu_eqn;
    cbn [DecimalNat.Unsigned.hd DecimalNat.Unsigned.tl DecimalPos.Unsigned.hd DecimalPos.Unsigned.tl];
    rewrite Nat2N.inj_add,Nat2N.inj_mul,IHdigits; reflexivity.
Qed.
Lemma decimal_of_N digits : N.of_nat (Nat.of_uint digits)=N.of_uint digits.
Proof.
  change (N.of_nat (Nat.of_uint digits)=Pos.of_uint digits).
  rewrite DecimalNat.Unsigned.of_uint_alt,DecimalPos.Unsigned.of_uint_alt; apply decimal_little_N.
Qed.
Lemma decimal_to_N n : N.to_uint (N.of_nat n)=Nat.to_uint n.
Proof.
  replace (N.of_nat n) with (N.of_uint (Nat.to_uint n)).
  - rewrite DecimalN.Unsigned.to_of; symmetry; pose proof (DecimalNat.Unsigned.to_of (Nat.to_uint n)) as Norm.
    rewrite DecimalNat.Unsigned.of_to in Norm; exact Norm.
  - rewrite <-decimal_of_N,DecimalNat.Unsigned.of_to; reflexivity.
Qed.
Definition binaryChild path digit := (10*path+N.of_nat digit)%N.
Definition binaryLocalLabel fn path marker :=
  (".Lca_"++fn++"_"++NilZero.string_of_uint (N.to_uint path)++marker)%string.
Definition binaryLabel c path marker := binaryLocalLabel (functionName c) path marker.
Lemma binary_child_nat path digit : binaryChild (N.of_nat path) digit=N.of_nat (child path digit).
Proof. unfold binaryChild,child; rewrite Nat2N.inj_add,Nat2N.inj_mul; reflexivity. Qed.
Lemma binary_local_label_nat fn path marker : binaryLocalLabel fn (N.of_nat path) marker=localLabel fn path marker.
Proof. unfold binaryLocalLabel,localLabel; rewrite decimal_to_N; reflexivity. Qed.
Lemma binary_label_nat c path marker : binaryLabel c (N.of_nat path) marker=label c path marker.
Proof. unfold binaryLabel,label; apply binary_local_label_nat. Qed.
Print Assumptions binary_local_label_nat.
End AguaLBinaryLabels.
