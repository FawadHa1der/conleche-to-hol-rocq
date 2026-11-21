(** Ordered permanent rule vectors use the original eleven-word stride and
    retain the full decoded source rule at each physical element. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentRule.
Import ListNotations X64Words AguaL AguaLArenaMemory
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentRule.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductivePermanentRuleVector.
Definition permanentRuleAddress base index:=W(U base+11*Z.of_nat index).
Definition PermanentRuleVector levels m base rules:=forall index rule,nth_error rules index=Some rule->
 PermanentOwned m(permanentRuleAddress base index)(W 11)/\PermanentRuleMeaning levels m(permanentRuleAddress base index)rule.
Theorem permanent_rule_vector_empty levels m base:PermanentRuleVector levels m base [].
Proof. intros index rule Found;rewrite nth_error_nil in Found;discriminate. Qed.
Theorem permanent_rule_vector_snoc levels m base rules rule:
 PermanentRuleVector levels m base rules->PermanentOwned m(permanentRuleAddress base(List.length rules))(W 11)->
 PermanentRuleMeaning levels m(permanentRuleAddress base(List.length rules))rule->PermanentRuleVector levels m base(rules++[rule]).
Proof.
 intros Vector Owned Meaning index value Found;destruct(Nat.lt_ge_cases index(List.length rules))as[Inside|Outside].
 - rewrite nth_error_app1 in Found by exact Inside;exact(Vector index value Found).
 - rewrite nth_error_app2 in Found by exact Outside.
   assert(Equal:index=List.length rules).
   { destruct(index-List.length rules)%nat eqn:Offset;[lia|cbn[nth_error]in Found;rewrite nth_error_nil in Found;discriminate]. }
   subst index;rewrite Nat.sub_diag in Found;cbn[nth_error]in Found;injection Found as <-;split;assumption.
Qed.
End AguaLFrontInductivePermanentRuleVector.
Print Assumptions AguaLFrontInductivePermanentRuleVector.permanent_rule_vector_snoc.
