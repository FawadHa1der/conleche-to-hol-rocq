(** The complete real rule-object source history preserves the selected
    workspace header and every word outside its three-word record. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInductiveObjectStepModel AguaLFrontInductiveObjectTrace
 AguaLFrontInductiveRuleOwnership AguaLFrontInductiveRuleLookups AguaLFrontInductiveRuleMember.
Import ListNotations X64Words AguaL AguaLFrontInductiveObjectStepModel AguaLFrontInductiveObjectTrace
 AguaLFrontInductiveRuleOwnership AguaLFrontInductiveRuleLookups AguaLFrontInductiveRuleMember.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRuleTrace.
Theorem ind_rule_trace_preserved p s want count signal final:
 IndRuleLookups p->IndObjectTrace p s want count signal final->forall base,
 locals s 1=W 3->locals s 2=base->RuleOwned(heap s)base->RulePreserved(heap s)(heap final)base.
Proof.
 intros Lookups Trace;induction Trace as[s want position trailing signal final View Returned Heap|
 s want position key start middle count signal final fuel View Result Frame Trace IH];intros base Kind Base Owned.
 - rewrite Heap;apply rule_preserved_refl;exact Owned.
 - destruct Result as[Normal[values[after[Call[Progress Middle]]]]].
   rewrite Kind,Base in Call.
   destruct(ind_rule_member p fuel s base(W(Z.of_nat position))(W(Z.of_nat(AguaLFrontKeyOracle.AguaLFrontKeyOracle.keyCode key)))
   (W(Z.of_nat start))values after Lookups Owned Call)as[_[_[Preserved _]]].
   destruct(ind_object_field_registers s(heap after)values position key start)as[AfterHeap[_[AfterKind[AfterBase Want]]]].
   assert(HeapMiddle:heap middle=heap after)by(rewrite Middle;exact AfterHeap).
   assert(MiddleKind:locals middle 1=W 3)by(rewrite Middle,AfterKind;exact Kind).
   assert(MiddleBase:locals middle 2=base)by(rewrite Middle,AfterBase;exact Base).
   assert(MiddleOwned:RuleOwned(heap middle)base)by(rewrite HeapMiddle;exact(rule_preserved_owned _ _ _ Preserved)).
   pose proof(IH base MiddleKind MiddleBase MiddleOwned)as Last.
   apply(rule_preserved_trans(heap s)(heap middle)(heap final)base);[rewrite HeapMiddle;exact Preserved|exact Last].
Qed.
End AguaLFrontInductiveRuleTrace.
Print Assumptions AguaLFrontInductiveRuleTrace.ind_rule_trace_preserved.
