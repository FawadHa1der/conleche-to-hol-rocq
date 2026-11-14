(** Complete checked scalar values, not only validity predicates. *)
From Stdlib Require Import ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Scan ScanUtf8Assembly ScanUtf8Checked ScanUtf8CheckedRange.
Open Scope Z_scope.
Unset Implicit Arguments.
Module ScanUtf8Scalar.
Lemma form2 w x : ScanUtf8Checked.assemble2 w x=
  if ScanUtf8Checked.verify2 w x then Some(ScanUtf8Assembly.assemble2 w x)else None.
Proof.
  pose proof(ScanUtf8Checked.verify2_isSome w x)as V.
  unfold ScanUtf8Checked.assemble2 in *.
  repeat match type of V with context[if ?b then _ else _]=>destruct b eqn:? end;
    cbn [ScanUtf8Checked.isSome]in V;rewrite V;reflexivity.
Qed.
Lemma form3 w x y : ScanUtf8Checked.assemble3 w x y=
  if ScanUtf8Checked.verify3 w x y then Some(ScanUtf8Assembly.assemble3 w x y)else None.
Proof.
  pose proof(ScanUtf8Checked.verify3_isSome w x y)as V.
  unfold ScanUtf8Checked.assemble3 in *.
  repeat match type of V with context[if ?b then _ else _]=>destruct b eqn:? end;
    cbn [ScanUtf8Checked.isSome]in V;rewrite V;reflexivity.
Qed.
Lemma form4 w x y z : ScanUtf8Checked.assemble4 w x y z=
  if ScanUtf8Checked.verify4 w x y z then Some(ScanUtf8Assembly.assemble4 w x y z)else None.
Proof.
  pose proof(ScanUtf8Checked.verify4_isSome w x y z)as V.
  unfold ScanUtf8Checked.assemble4 in *.
  repeat match type of V with context[if ?b then _ else _]=>destruct b eqn:? end;
    cbn [ScanUtf8Checked.isSome]in V;rewrite V;reflexivity.
Qed.
Lemma second3_valid w x : ScanUtf8CheckedRange.second3 w x=true -> Scan.cont x=true.
Proof.
  destruct(Scan.cont x)eqn:C;[reflexivity|rewrite(ScanUtf8CheckedRange.second3_cont w x C);discriminate].
Qed.
Lemma second4_valid w x : ScanUtf8CheckedRange.second4 w x=true -> Scan.cont x=true.
Proof.
  destruct(Scan.cont x)eqn:C;[reflexivity|rewrite(ScanUtf8CheckedRange.second4_cont w x C);discriminate].
Qed.
Theorem assemble2 w x : (192<=w<=223)%nat -> (x<256)%nat ->
  option_map Z.to_nat(ScanUtf8Checked.assemble2 w x)=
    if Scan.inRange 194 223 w && Scan.cont x then Some((w-192)*64+x-128)%nat else None.
Proof.
  intros W X;rewrite form2,(ScanUtf8CheckedRange.verify2 w x W X).
  destruct(Scan.inRange 194 223 w && Scan.cont x)eqn:C;[|reflexivity].
  apply andb_true_iff in C;destruct C as[_ C];rewrite(ScanUtf8CheckedRange.value2 w x W C).
  apply ScanUtf8CheckedRange.cont_bounds in C;cbn [option_map];f_equal;lia.
Qed.
Theorem assemble3 w x y : (224<=w<=239)%nat -> (x<256)%nat -> (y<256)%nat ->
  option_map Z.to_nat(ScanUtf8Checked.assemble3 w x y)=
    if ScanUtf8CheckedRange.second3 w x && Scan.cont y
    then Some((w-224)*4096+(x-128)*64+y-128)%nat else None.
Proof.
  intros W X Y;rewrite form3,(ScanUtf8CheckedRange.verify3 w x y W X Y).
  destruct(ScanUtf8CheckedRange.second3 w x && Scan.cont y)eqn:C;[|reflexivity].
  apply andb_true_iff in C;destruct C as[C D];apply second3_valid in C.
  rewrite(ScanUtf8CheckedRange.value3 w x y W C D).
  apply ScanUtf8CheckedRange.cont_bounds in C;apply ScanUtf8CheckedRange.cont_bounds in D.
  cbn [option_map];f_equal;lia.
Qed.
Theorem assemble4 w x y z : (240<=w<=247)%nat -> (x<256)%nat -> (y<256)%nat -> (z<256)%nat ->
  option_map Z.to_nat(ScanUtf8Checked.assemble4 w x y z)=
    if Scan.inRange 240 244 w && ScanUtf8CheckedRange.second4 w x && Scan.cont y && Scan.cont z
    then Some((w-240)*262144+(x-128)*4096+(y-128)*64+z-128)%nat else None.
Proof.
  intros W X Y Z;rewrite form4,(ScanUtf8CheckedRange.verify4 w x y z W X Y Z).
  destruct(Scan.inRange 240 244 w && ScanUtf8CheckedRange.second4 w x && Scan.cont y && Scan.cont z)eqn:C;
    [|reflexivity].
  repeat rewrite andb_true_iff in C;destruct C as[[[_ C]D]E];apply second4_valid in C.
  rewrite(ScanUtf8CheckedRange.value4 w x y z W C D E).
  apply ScanUtf8CheckedRange.cont_bounds in C;apply ScanUtf8CheckedRange.cont_bounds in D;
    apply ScanUtf8CheckedRange.cont_bounds in E.
  cbn [option_map];f_equal;replace 262144%nat with(64*4096)%nat by reflexivity;lia.
Qed.
End ScanUtf8Scalar.
Print Assumptions ScanUtf8Scalar.assemble2.
Print Assumptions ScanUtf8Scalar.assemble3.
Print Assumptions ScanUtf8Scalar.assemble4.
