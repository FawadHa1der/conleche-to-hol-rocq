(** Full permanent rule records supply the entire concrete RHS-key sequence
    and raw expressions; no caller-provided expected RHS vector is needed. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLFrontDeclRowMeaning AguaLFrontInductivePermanentRule
 AguaLFrontInductivePermanentRuleVector SourceUsedConstantsReferences AguaLHoistRulesGo AguaLHoistRuleKeys AguaLHoistRuleReadback.
Import ListNotations X64Words AguaL AguaLFrontDeclRowMeaning AguaLFrontInductivePermanentRule
 AguaLFrontInductivePermanentRuleVector SourceUsedConstantsReferences AguaLHoistRulesGo AguaLHoistRuleKeys.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistRuleVectorReadback.
Theorem suffix levels m base rules:
 forall position cursor,
 U cursor=Z.of_nat position->Z.of_nat(position+List.length rules)<wordModulus->
 (forall offset rule,nth_error rules offset=Some rule->PermanentRuleMeaning levels m(permanentRuleAddress base(position+offset))rule)->
 exists keys expressions,RuleKeys m base cursor keys/\List.length keys=List.length rules/\
 Forall2(FullExpressionReadback levels m)keys expressions/\
 Forall2(fun expression rule=>references expression=references(rr_rhs rule))expressions rules.
Proof.
 induction rules as[|rule rest IH];intros position cursor Cursor Bound Rows.
 - exists[],[];repeat split;constructor.
 - pose proof(Rows 0%nat rule eq_refl)as Head;rewrite Nat.add_0_r in Head.
   assert(Index:Z.to_nat(U cursor)=position)by(rewrite Cursor;apply Nat2Z.id).
   rewrite <-Index in Head.
   destruct(AguaLHoistRuleReadback.key levels m base cursor rule Head)as[expression[Read References]].
   assert(Next:U(add cursor(W 1))=Z.of_nat(Datatypes.S position)).
   { rewrite add_unsigned;change(U(W 1))with 1;rewrite Cursor,Nat2Z.inj_succ;apply Z.mod_small;cbn[List.length]in Bound;rewrite Nat2Z.inj_add,Nat2Z.inj_succ in Bound;lia. }
   assert(NextBound:Z.of_nat(Datatypes.S position+List.length rest)<wordModulus).
   { replace(Datatypes.S position+List.length rest)%nat with(position+List.length(rule::rest))%nat by(cbv[List.length];lia);exact Bound. }
   assert(Tail:forall offset next,nth_error rest offset=Some next->PermanentRuleMeaning levels m(permanentRuleAddress base(Datatypes.S position+offset))next).
   { intros offset next Found;replace(Datatypes.S position+offset)%nat with(position+Datatypes.S offset)%nat by lia;apply(Rows(Datatypes.S offset)next Found). }
   destruct(IH(Datatypes.S position)(add cursor(W 1))Next NextBound Tail)
   as[keys[expressions[Keys[Length[Readbacks Remaining]]]]].
   exists(ruleKey m base cursor::keys),(expression::expressions);split;[exact(conj eq_refl Keys)|split].
   + cbn[List.length];rewrite Length;reflexivity.
   + split;constructor;assumption.
Qed.
Theorem vector levels m base rules:
 PermanentRuleVector levels m base rules->Z.of_nat(List.length rules)<wordModulus->
 exists keys expressions,RuleKeys m base(W 0)keys/\List.length keys=List.length rules/\
 Forall2(FullExpressionReadback levels m)keys expressions/\
 Forall2(fun expression rule=>references expression=references(rr_rhs rule))expressions rules.
Proof.
 intros Vector Bound;apply(suffix levels m base rules 0%nat(W 0));[reflexivity|exact Bound|].
 intros offset rule Found;exact(proj2(Vector offset rule Found)).
Qed.
End AguaLHoistRuleVectorReadback.
Print Assumptions AguaLHoistRuleVectorReadback.vector.
