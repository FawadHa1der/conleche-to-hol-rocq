(** Actual rule-field stores update the corresponding source record and
    seen bit while retaining every previously established field value. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory ScanTypes AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveRuleWrite AguaLFrontInductiveRuleOwnership AguaLFrontInductiveRuleSeen.
Import ListNotations X64Words AguaL AguaLArenaMemory ScanTypes AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveRuleWrite AguaLFrontInductiveRuleOwnership AguaLFrontInductiveRuleSeen.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRuleSeenWrite.
Local Opaque U W add.
Theorem rule_seen_write m base seen record index value:
 RuleOwned m base->RuleSeen m base seen record->(index<3)%nat->Z.of_nat value<wordModulus->
 RuleSeen(indFieldMemory m(W 3)base(W(Z.of_nat index))(W(Z.of_nat value)))base
 (Nat.lor seen(2^index))(ruleSet record index value).
Proof.
 intros[Ready Block]Seen Index Range other Other Bit.
 assert(WordIndex:U(W(Z.of_nat index))<3)by(rewrite rule_index_word by exact Index;lia).
 destruct(ind_rule_write m base(W(Z.of_nat index))(W(Z.of_nat value))Ready Block WordIndex)
 as[_[_[_[Read[_[Retained _]]]]]].
 destruct(Nat.eq_dec index other)as[Same|Different].
 - subst other;rewrite rule_set_here by exact Index;split;[exact Read|exact Range].
 - rewrite rule_set_other by assumption.
   rewrite Nat.lor_spec,rule_mask_bit in Bit by assumption.
   assert(DifferentBit:Nat.eqb index other=false)by(apply Nat.eqb_neq;exact Different);rewrite DifferentBit in Bit.
   rewrite Bool.orb_false_r in Bit;destruct(Seen other Other Bit)as[OldRead OldRange].
   split;[|exact OldRange].
   rewrite Retained;[exact OldRead|rewrite rule_index_word by exact Other;lia|].
   intro Same;apply(f_equal U)in Same;rewrite !rule_index_word in Same by assumption;apply Different,Nat2Z.inj;exact Same.
Qed.
End AguaLFrontInductiveRuleSeenWrite.
Print Assumptions AguaLFrontInductiveRuleSeenWrite.rule_seen_write.
