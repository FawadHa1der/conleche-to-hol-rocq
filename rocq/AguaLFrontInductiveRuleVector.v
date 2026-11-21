(** Ordered typed rules occupy consecutive three-word records. The relation
    keeps ownership and full RuleRec metadata for every physical element. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory ScanTypes AguaLFrontInductiveWorkCode
 AguaLFrontInductiveRuleOwnership AguaLFrontInductiveRuleSeen AguaLFrontInductiveRuleLifetime.
Import ListNotations X64Words AguaL AguaLArenaMemory ScanTypes AguaLFrontInductiveWorkCode
 AguaLFrontInductiveRuleOwnership AguaLFrontInductiveRuleSeen AguaLFrontInductiveRuleLifetime.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRuleVector.
Definition ruleAddress base index:=W(U base+3*Z.of_nat index).
Definition RuleVector m base records:=forall index record,nth_error records index=Some record->
 RuleOwned m(ruleAddress base index)/\RuleStored m(ruleAddress base index)record.
Local Opaque U W add.
Theorem rule_vector_empty m base:RuleVector m base [].
Proof. intros index record Found;rewrite nth_error_nil in Found;discriminate. Qed.
Theorem rule_vector_retained m final base records:
 RuleVector m base records->WorkReady final 71->
 U(readWord m(tier0 71)(W 0))<=U(readWord final(tier0 71)(W 0))->
 WorkPrefix m final 71(readWord m(tier0 71)(W 0))->RuleVector final base records.
Proof.
 intros Vector Ready Growth Prefix index record Found;destruct(Vector index record Found)as[Owned Stored].
 exact(rule_stored_retained m final(ruleAddress base index)record Owned Stored Ready Growth Prefix).
Qed.
Theorem rule_vector_snoc m base records record:
 RuleVector m base records->RuleOwned m(ruleAddress base(List.length records))->
 RuleStored m(ruleAddress base(List.length records))record->RuleVector m base(records++[record]).
Proof.
 intros Vector Owned Stored index value Found;destruct(Nat.lt_ge_cases index(List.length records))as[Inside|Outside].
 - rewrite nth_error_app1 in Found by exact Inside;exact(Vector index value Found).
 - rewrite nth_error_app2 in Found by exact Outside.
   assert(Equal:index=List.length records).
   { destruct(index-List.length records)%nat eqn:Offset;[lia|cbn[nth_error]in Found;rewrite nth_error_nil in Found;discriminate]. }
   subst index;rewrite Nat.sub_diag in Found;cbn[nth_error]in Found;injection Found as <-;split;assumption.
Qed.
End AguaLFrontInductiveRuleVector.
Print Assumptions AguaLFrontInductiveRuleVector.rule_vector_snoc.
