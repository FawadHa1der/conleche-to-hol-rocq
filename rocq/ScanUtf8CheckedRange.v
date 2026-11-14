(** The bit-mask assembler's rejection conditions are exactly the scanner's
    lead/continuation ranges, including overlong encodings and surrogates. *)
From Stdlib Require Import ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Scan ScanUtf8ByteClass ScanUtf8Assembly ScanUtf8Checked.
Open Scope Z_scope.
Unset Implicit Arguments.
Module ScanUtf8CheckedRange.
Definition second3 w x :=
  if Nat.eqb w 224 then Scan.inRange 160 191 x else
  if Nat.eqb w 237 then Scan.inRange 128 159 x else Scan.cont x.
Definition second4 w x :=
  if Nat.eqb w 240 then Scan.inRange 144 191 x else
  if Nat.eqb w 244 then Scan.inRange 128 143 x else Scan.cont x.
Lemma cont_bounds x : Scan.cont x=true -> (128<=x<=191)%nat.
Proof. unfold Scan.cont,Scan.inRange;rewrite andb_true_iff,!Nat.leb_le;tauto. Qed.

Ltac comparison_facts := repeat match goal with
  | H:Z.ltb _ _=true |- _ => apply Z.ltb_lt in H
  | H:Z.ltb _ _=false |- _ => apply Z.ltb_ge in H
  | H:Z.leb _ _=true |- _ => apply Z.leb_le in H
  | H:Z.leb _ _=false |- _ => apply Z.leb_gt in H
  | H:Nat.ltb _ _=true |- _ => apply Nat.ltb_lt in H
  | H:Nat.ltb _ _=false |- _ => apply Nat.ltb_ge in H
  | H:Nat.leb _ _=true |- _ => apply Nat.leb_le in H
  | H:Nat.leb _ _=false |- _ => apply Nat.leb_gt in H
  | H:Nat.eqb _ _=true |- _ => apply Nat.eqb_eq in H
  | H:Nat.eqb _ _=false |- _ => apply Nat.eqb_neq in H
  end.
Ltac comparison_cases :=
  repeat match goal with
  | |- context[Z.ltb ?a ?b] => destruct(Z.ltb a b)eqn:?
  | |- context[Z.leb ?a ?b] => destruct(Z.leb a b)eqn:?
  | |- context[Nat.ltb ?a ?b] => destruct(Nat.ltb a b)eqn:?
  | |- context[Nat.leb ?a ?b] => destruct(Nat.leb a b)eqn:?
  | |- context[Nat.eqb ?a ?b] => destruct(Nat.eqb a b)eqn:?
  end;comparison_facts;cbn;try reflexivity;lia.
Lemma second3_cont w x : Scan.cont x=false -> second3 w x=false.
Proof. unfold second3,Scan.cont,Scan.inRange;intro H;comparison_cases. Qed.
Lemma second4_cont w x : Scan.cont x=false -> second4 w x=false.
Proof. unfold second4,Scan.cont,Scan.inRange;intro H;comparison_cases. Qed.

Lemma value2 w x : (192<=w<=223)%nat -> Scan.cont x=true ->
  ScanUtf8Assembly.assemble2 w x=(Z.of_nat w-192)*64+(Z.of_nat x-128).
Proof.
  intros W X;apply cont_bounds in X;rewrite ScanUtf8Assembly.assemble2_exact.
  rewrite(ScanUtf8Assembly.block_mod _ 192 32),(ScanUtf8Assembly.block_mod _ 128 64)
    by (try reflexivity;lia);reflexivity.
Qed.
Lemma value3 w x y : (224<=w<=239)%nat -> Scan.cont x=true -> Scan.cont y=true ->
  ScanUtf8Assembly.assemble3 w x y=
    (Z.of_nat w-224)*4096+(Z.of_nat x-128)*64+(Z.of_nat y-128).
Proof.
  intros W X Y;apply cont_bounds in X;apply cont_bounds in Y.
  rewrite ScanUtf8Assembly.assemble3_exact.
  rewrite(ScanUtf8Assembly.block_mod _ 224 16),!(ScanUtf8Assembly.block_mod _ 128 64)
    by (try reflexivity;lia);reflexivity.
Qed.
Lemma value4 w x y z : (240<=w<=247)%nat -> Scan.cont x=true -> Scan.cont y=true -> Scan.cont z=true ->
  ScanUtf8Assembly.assemble4 w x y z=
    (Z.of_nat w-240)*262144+(Z.of_nat x-128)*4096+(Z.of_nat y-128)*64+(Z.of_nat z-128).
Proof.
  intros W X Y Z;apply cont_bounds in X;apply cont_bounds in Y;apply cont_bounds in Z.
  rewrite ScanUtf8Assembly.assemble4_exact.
  rewrite(ScanUtf8Assembly.block_mod _ 240 8),!(ScanUtf8Assembly.block_mod _ 128 64)
    by (try reflexivity;lia);reflexivity.
Qed.
Theorem verify2 w x : (192<=w<=223)%nat -> (x<256)%nat ->
  ScanUtf8Checked.verify2 w x=Scan.inRange 194 223 w && Scan.cont x.
Proof.
  intros W X;unfold ScanUtf8Checked.verify2;rewrite ScanUtf8ByteClass.invalid_complement,
    ScanUtf8ByteClass.continuation_range by exact X.
  destruct(Scan.cont x)eqn:C;cbn;[|symmetry;apply andb_false_r].
  rewrite(value2 w x W C);apply cont_bounds in C;unfold Scan.inRange;comparison_cases.
Qed.
Theorem verify3 w x y : (224<=w<=239)%nat -> (x<256)%nat -> (y<256)%nat ->
  ScanUtf8Checked.verify3 w x y=second3 w x && Scan.cont y.
Proof.
  intros W X Y;unfold ScanUtf8Checked.verify3;rewrite !ScanUtf8ByteClass.invalid_complement,
    (ScanUtf8ByteClass.continuation_range x X),(ScanUtf8ByteClass.continuation_range y Y).
  destruct(Scan.cont x)eqn:C, (Scan.cont y)eqn:D;cbn;
    try(rewrite(second3_cont w x C);reflexivity);try(symmetry;apply andb_false_r).
  rewrite(value3 w x y W C D);apply cont_bounds in C;apply cont_bounds in D.
  unfold second3,Scan.cont,Scan.inRange;comparison_cases.
Qed.
Theorem verify4 w x y z : (240<=w<=247)%nat -> (x<256)%nat -> (y<256)%nat -> (z<256)%nat ->
  ScanUtf8Checked.verify4 w x y z=
    Scan.inRange 240 244 w && second4 w x && Scan.cont y && Scan.cont z.
Proof.
  intros W X Y Z;unfold ScanUtf8Checked.verify4;rewrite !ScanUtf8ByteClass.invalid_complement,
    (ScanUtf8ByteClass.continuation_range x X),(ScanUtf8ByteClass.continuation_range y Y),
    (ScanUtf8ByteClass.continuation_range z Z).
  destruct(Scan.cont x)eqn:C, (Scan.cont y)eqn:D,(Scan.cont z)eqn:E;cbn;
    try(rewrite(second4_cont w x C),!andb_false_r;reflexivity);
    try(rewrite !andb_false_r;reflexivity).
  rewrite(value4 w x y z W C D E);apply cont_bounds in C;apply cont_bounds in D;apply cont_bounds in E.
  unfold second4,Scan.cont,Scan.inRange;comparison_cases.
Qed.
End ScanUtf8CheckedRange.
Print Assumptions ScanUtf8CheckedRange.verify2.
Print Assumptions ScanUtf8CheckedRange.verify3.
Print Assumptions ScanUtf8CheckedRange.verify4.
