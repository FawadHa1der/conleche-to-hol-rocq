(** The physically stored rule RHS has exactly the decoded source rule's
    references. The literal-byte decoder cannot add or remove dependencies. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLFrontDeclRowMeaning AguaLFrontUtf8Declarations
 AguaLFrontInductivePermanentWords AguaLFrontInductiveRuleInstallCode AguaLFrontInductivePermanentRule
 AguaLFrontInductivePermanentRuleVector SourceUsedConstantsReferences SourceUsedConstantsUtf8 AguaLHoistRulesGo.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontDeclRowMeaning AguaLFrontUtf8Declarations
 AguaLFrontInductivePermanentWords AguaLFrontInductiveRuleInstallCode AguaLFrontInductivePermanentRule
 AguaLFrontInductivePermanentRuleVector SourceUsedConstantsReferences AguaLHoistRulesGo.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistRuleReadback.
Theorem address base cursor:add base(mul(W 11)cursor)=permanentRuleAddress base(Z.to_nat(U cursor)).
Proof.
 unfold permanentRuleAddress;rewrite Z2Nat.id by exact(proj1(U_range cursor)).
 change(W(U base+U(mul(W 11)cursor))=W(U base+11*U cursor));rewrite mul_unsigned;change(U(W 11))with 11.
 rewrite(Z.add_comm(U base)),W_add_mod,Z.add_comm;reflexivity.
Qed.
Theorem rhs levels m q rule:PermanentRuleMeaning levels m q rule->
 exists expression,FullExpressionReadback levels m(readWord m(tier0 68)(add q(W 8)))expression/\
 references expression=references(rr_rhs rule).
Proof.
 intros[nh[fields[eh[name[expression[Fields[Name[Expression Decode]]]]]]]].
 pose proof(Fields 8%nat ltac:(lia))as RHS;change(readWord m(tier0 68)(add q(W 8))=eh)in RHS.
 exists expression;rewrite RHS;split;[exact Expression|].
 pose proof(proj2(proj2(proj2(proj2(proj2(proj2(decode_rule_metadata _ _ Decode)))))))as Decoded.
 cbn[rr_rhs]in Decoded;symmetry;exact(SourceUsedConstantsUtf8.expression _ _ Decoded).
Qed.
Theorem key levels m base cursor rule:PermanentRuleMeaning levels m(permanentRuleAddress base(Z.to_nat(U cursor)))rule->
 exists expression,FullExpressionReadback levels m(ruleKey m base cursor)expression/\references expression=references(rr_rhs rule).
Proof. intro Meaning;unfold ruleKey;rewrite address;apply rhs;exact Meaning. Qed.
End AguaLHoistRuleReadback.
Print Assumptions AguaLHoistRuleReadback.key.
