(** Finite classifier decision code executes with one interpreter unfolding.
    Safety concerns only reached byte reads, not the desired return result. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontReadOnlyExpr AguaLFrontReadOnlySafe AguaLFrontKeyDecision.
Import ListNotations X64Words AguaL AguaLFrontReadOnlyExpr AguaLFrontReadOnlySafe AguaLFrontKeyDecision.
Set Implicit Arguments.
Module AguaLFrontDecisionComplete.
Fixpoint DecisionSafe d s:Prop:=match d with
 |Code _=>True
 |Choice c a b=>CondSafe c s/\if readCond c s then DecisionSafe a s else DecisionSafe b s end.
Theorem decision_complete p k d s:DecisionSafe d s ->
 step p k(decisionCode d)s=Ok(Returned[decisionValue d s],s).
Proof.
 induction d;cbn[DecisionSafe decisionCode decisionValue step evalArgs evalE bind];intro Safe;[reflexivity|].
 destruct Safe as[Condition Branch];rewrite(read_cond_complete Condition);cbn[bind].
 destruct(readCond c s);[rewrite(IHd1 Branch);reflexivity|exact(IHd2 Branch)].
Qed.
Theorem decision_invoke_complete p fuel name fd d args s:
 lookup p name=Some fd ->body fd=decisionCode d ->
 DecisionSafe d(State(heap s)(localsInit args)) ->
 invoke p(exec p(Datatypes.S fuel))name args s=
 Ok([decisionValue d(State(heap s)(localsInit args))],s).
Proof.
 intros Lookup Body Safe;unfold invoke;rewrite Lookup,Body;cbn[exec].
 rewrite(decision_complete p(exec p fuel)d _ Safe);cbn[bind retVal heap];destruct s;reflexivity.
Qed.
End AguaLFrontDecisionComplete.
Print Assumptions AguaLFrontDecisionComplete.decision_invoke_complete.
