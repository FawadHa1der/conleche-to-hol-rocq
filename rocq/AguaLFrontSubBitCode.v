(** Actual staged sub_bit dispatch, shared by the emitted sub_rec scanner. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontKeyDecision.
Import ListNotations X64Words AguaL AguaLFrontKeyDecision.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSubBitCode.
Fixpoint bitCases (entries:list(nat*nat)) : decision := match entries with
 |[]=>Code(W 0)
 |(key,bit)::rest=>Choice(Compare Eq(Var 1)(Const(W(Z.of_nat key))))(Code(W(Z.of_nat bit)))(bitCases rest)end.
Definition subBitDecision :=
 Choice(Compare Eq(Var 0)(Const(W 2)))(bitCases[(3,1);(13,2)]%nat)
 (Choice(COr(Compare Eq(Var 0)(Const(W 29)))(Compare Eq(Var 0)(Const(W 14))))
  (bitCases[(5,1);(6,2);(34,4);(61,8)]%nat)
 (Choice(Compare Eq(Var 0)(Const(W 30)))(bitCases[(6,1);(34,2);(37,4);(61,8);(65,16)]%nat)
 (Choice(Compare Eq(Var 0)(Const(W 9)))(bitCases[(34,1);(64,2)]%nat)
 (Choice(Compare Eq(Var 0)(Const(W 48)))(bitCases[(17,1);(58,2);(62,4)]%nat)
 (Choice(Compare Eq(Var 0)(Const(W 56)))(bitCases[(47,1);(56,2)]%nat)
 (Choice(Compare Eq(Var 0)(Const(W 38)))(bitCases[(16,1);(47,2)]%nat)(Code(W 0)))))))).
Definition exactSubBit := FunDecl 2 2(decisionCode subBitDecision).
Definition subBitValue m kind key :=decisionValue subBitDecision(State m(localsInit[kind;key])).
Theorem sub_bit_shape : decisionShape subBitDecision=true.
Proof. vm_compute;reflexivity. Qed.
Theorem sub_bit_invoke p fuel name s kind key values final :
 lookup p name=Some exactSubBit ->
 invoke p(exec p fuel)name[kind;key]s=Ok(values,final) ->
 values=[subBitValue(heap s)kind key] /\ final=s.
Proof.
 intros Lookup Run;exact(@decision_invoke p fuel name exactSubBit subBitDecision
 [kind;key]s values final Lookup eq_refl sub_bit_shape Run).
Qed.
End AguaLFrontSubBitCode.
Print Assumptions AguaLFrontSubBitCode.sub_bit_invoke.
