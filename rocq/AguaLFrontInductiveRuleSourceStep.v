(** Strict source-rule parsing exposes recognized scalar fields, duplicate
    checks, typed updates and the required-field test at object closure. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes ScanCursorResult ScanCursorObject ScanCursorObjectReaders ScanCursorRule ScanCursorNumber
 AguaLFrontSourceSlotNat AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceObjectPrefix AguaLFrontSourceObjectMember
 AguaLFrontInductiveRuleSeen AguaLFrontInductiveRuleSourceSlots.
Import ListNotations ScanTypes ScanCursorResult ScanCursorObject AguaLFrontSourceSlotNat
 AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceObjectPrefix AguaLFrontSourceObjectMember
 AguaLFrontInductiveRuleSeen AguaLFrontInductiveRuleSourceSlots.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRuleSourceStep.
Definition ruleLoop b cursor want seen record:=successOnly(scanLoop ScanCursorRule.fields 7 b cursor want seen record).
Theorem rule_source_close b cursor want seen record position trailing result ending:
 memberView b cursor want=MemberClose position trailing->ruleLoop b cursor want seen record=Some(result,ending)->
 Nat.land seen 7=7/\result=record/\ending=S position.
Proof.
 intros View Parsed;unfold ruleLoop in Parsed;rewrite object_member,View in Parsed;cbn[finishComplete]in Parsed.
 destruct(trailing&&negb(seen=?0));[discriminate|].
 destruct(negb(Nat.land seen 7=?7))eqn:Complete;[discriminate|].
 apply Bool.negb_false_iff,Nat.eqb_eq in Complete;injection Parsed as <- <-;auto.
Qed.
Theorem rule_source_field b cursor want seen record position key start result ending:
 memberView b cursor want=MemberField position key start->ruleLoop b cursor want seen record=Some(result,ending)->
 exists index value endpoint,ruleKeyIndex key=Some index/\Nat.land seen(2^index)=0/\
 ScanCursorObjectReaders.natural b start=Success value endpoint/\position<endpoint/\
 ruleLoop b endpoint false(Nat.lor seen(2^index))(ruleSet record index value)=Some(result,ending).
Proof.
 intros View Parsed;unfold ruleLoop in Parsed;rewrite object_member,View in Parsed;cbn[finishComplete]in Parsed.
 rewrite rule_source_fields in Parsed;destruct(ruleKeyIndex key)as[index|]eqn:Key;[|discriminate].
 cbn[mask read slotOf]in Parsed;destruct(negb(Nat.land seen(2^index)=?0))eqn:Fresh;[discriminate|].
 destruct(ScanCursorObjectReaders.natural b start)as[value endpoint|tag errorPosition]eqn:Natural;[|discriminate].
 cbn[mapResult]in Parsed;destruct(position<?endpoint)eqn:Progress;[|discriminate].
 apply Bool.negb_false_iff,Nat.eqb_eq in Fresh;apply Nat.ltb_lt in Progress.
 exists index,value,endpoint;repeat split;assumption.
Qed.
Theorem rule_source_natural_bounds b start value ending:
 ScanCursorObjectReaders.natural b start=Success value ending->start<ending/\ending<=length b.
Proof.
 unfold ScanCursorObjectReaders.natural.
 destruct(ScanCursorNumber.numEnd b start=?start)eqn:Empty;[discriminate|].
 intro Parsed;injection Parsed as <- <-;apply Nat.eqb_neq in Empty.
 destruct(num_end_bounds b start)as[Low High].
 destruct(Nat.le_ge_cases start(length b))as[Inside|Outside].
 - rewrite Nat.max_r in High by exact Inside;lia.
 - rewrite Nat.max_l in High by exact Outside;lia.
Qed.
End AguaLFrontInductiveRuleSourceStep.
Print Assumptions AguaLFrontInductiveRuleSourceStep.rule_source_field.
