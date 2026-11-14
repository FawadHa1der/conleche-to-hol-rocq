(** Unrestricted-word sub_bit agrees with the natural numeric-key dispatch.
    No key-range premise is needed: unknown keys and kinds return zero. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontReadOnlyExpr AguaLFrontKeyDecision
 AguaLFrontKeyWords AguaLFrontSubBitCode.
Import ListNotations X64Words AguaL AguaLFrontReadOnlyExpr AguaLFrontKeyDecision
 AguaLFrontKeyWords AguaLFrontSubBitCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSubBitValue.
Fixpoint bitValue (entries:list(nat*nat))(key:nat) : nat :=match entries with
 |[]=>O|(entry,bit)::rest=>if Nat.eqb key entry then bit else bitValue rest key end.
Definition subBitNatural (kind key:nat) : nat :=
 if Nat.eqb kind 2 then bitValue[(3,1);(13,2)]%nat key else
 if Nat.eqb kind 29||Nat.eqb kind 14 then bitValue[(5,1);(6,2);(34,4);(61,8)]%nat key else
 if Nat.eqb kind 30 then bitValue[(6,1);(34,2);(37,4);(61,8);(65,16)]%nat key else
 if Nat.eqb kind 9 then bitValue[(34,1);(64,2)]%nat key else
 if Nat.eqb kind 48 then bitValue[(17,1);(58,2);(62,4)]%nat key else
 if Nat.eqb kind 56 then bitValue[(47,1);(56,2)]%nat key else
 if Nat.eqb kind 38 then bitValue[(16,1);(47,2)]%nat key else O.
Local Opaque word U W byte eqb.
Lemma bit_cases_value entries s :
 Forall(fun entry=>Z.of_nat(fst entry)<wordModulus)entries ->
 decisionValue(bitCases entries)s=W(Z.of_nat(bitValue entries(Z.to_nat(U(locals s 1%nat))))).
Proof.
 intro Bounds;induction entries as[|[key bit]entries IH];[reflexivity|].
 inversion Bounds;subst;cbn[bitCases decisionValue readCond readExpr evalCmp bitValue].
 rewrite word_eq_natural by (cbn in *;lia).
 rewrite Nat2Z.id;destruct(Nat.eqb(Z.to_nat(U(locals s 1%nat)))key);[reflexivity|apply IH;assumption].
Qed.
Lemma sub_bit_value m kind key : subBitValue m kind key=
 W(Z.of_nat(subBitNatural(Z.to_nat(U kind))(Z.to_nat(U key)))).
Proof.
 unfold subBitValue,subBitDecision.
 cbn[decisionValue readCond readExpr evalCmp localsInit locals nth].
 repeat rewrite bit_cases_value by (repeat constructor;cbn;unfold wordModulus;lia).
 repeat rewrite word_eq_natural by (unfold wordModulus;lia).
 cbn[Z.to_nat Pos.to_nat locals localsInit nth];unfold subBitNatural.
 change(PosDef.Pos.to_nat 2)with 2%nat;change(PosDef.Pos.to_nat 29)with 29%nat.
 change(PosDef.Pos.to_nat 14)with 14%nat;change(PosDef.Pos.to_nat 30)with 30%nat.
 change(PosDef.Pos.to_nat 9)with 9%nat;change(PosDef.Pos.to_nat 48)with 48%nat.
 change(PosDef.Pos.to_nat 56)with 56%nat;change(PosDef.Pos.to_nat 38)with 38%nat.
 repeat match goal with |-context[if ?test then _ else _]=>destruct test end;reflexivity.
Qed.
End AguaLFrontSubBitValue.
Print Assumptions AguaLFrontSubBitValue.sub_bit_value.
