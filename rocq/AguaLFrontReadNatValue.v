(** Fuel-free actual numeric payload value, preserving the packed dispatch
    and long-number sentinel. Completion follows from the real scalar span. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontReadNatExecution AguaLFrontReadNatTotal.
Import ListNotations X64Words AguaL AguaLFrontReadNatExecution AguaLFrontReadNatTotal.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontReadNatValue.
Definition readNatValue m index ending:=
 match readNatModel(Datatypes.S(Z.to_nat(U ending-U index)))m index ending with
 |Some value=>value|None=>W 0 end.
Theorem read_nat_value_model m index ending:
 readNatModel(Datatypes.S(Z.to_nat(U ending-U index)))m index ending=Some(readNatValue m index ending).
Proof.
 destruct(read_nat_complete(Datatypes.S(Z.to_nat(U ending-U index)))m index ending ltac:(lia))as[value Run].
 unfold readNatValue;rewrite Run;reflexivity.
Qed.
Theorem read_nat_model_value fuel m index ending value:
 readNatModel fuel m index ending=Some value ->value=readNatValue m index ending.
Proof.
 intro Run;eapply read_nat_unique;[exact Run|apply read_nat_value_model].
Qed.
End AguaLFrontReadNatValue.
Print Assumptions AguaLFrontReadNatValue.read_nat_value_model.
Print Assumptions AguaLFrontReadNatValue.read_nat_model_value.
