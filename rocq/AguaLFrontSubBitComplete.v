(** Actual sub_bit execution exists on every word pair. This theorem does
    not assume a successful invocation or a classifier range restriction. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontReadOnlyExpr AguaLFrontReadOnlySafe
 AguaLFrontKeyDecision AguaLFrontDecisionComplete AguaLFrontSubBitCode.
Import ListNotations X64Words AguaL AguaLFrontReadOnlyExpr AguaLFrontReadOnlySafe
 AguaLFrontKeyDecision AguaLFrontDecisionComplete AguaLFrontSubBitCode.
Unset Implicit Arguments.
Module AguaLFrontSubBitComplete.
Lemma bit_cases_safe entries s:DecisionSafe(bitCases entries)s.
Proof.
 induction entries as[|[key bit]entries IH];[exact I|].
 cbn[bitCases DecisionSafe CondSafe ReadSafe];split;[auto|].
 destruct(readCond(Compare Eq(Var 1)(Const(W(Z.of_nat key))))s);auto.
Qed.
Theorem sub_bit_safe s:DecisionSafe subBitDecision s.
Proof.
 unfold subBitDecision;cbn[DecisionSafe CondSafe ReadSafe].
 repeat first[exact I|apply bit_cases_safe|split|intro|
  match goal with|-context[if ?test then _ else _]=>destruct test end].
Qed.
Theorem sub_bit_complete p fuel name s kind key:
 lookup p name=Some exactSubBit ->
 invoke p(exec p(Datatypes.S fuel))name[kind;key]s=Ok([subBitValue(heap s)kind key],s).
Proof.
 intro Lookup;apply(@decision_invoke_complete p fuel name exactSubBit subBitDecision[kind;key]s Lookup eq_refl).
 apply sub_bit_safe.
Qed.
End AguaLFrontSubBitComplete.
Print Assumptions AguaLFrontSubBitComplete.sub_bit_complete.
