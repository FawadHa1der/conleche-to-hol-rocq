(** Structural continuation semantics preserves heap equivalence through
    arbitrary nested control, break/return/abort paths and actual calls. *)
From Stdlib Require Import Bool.Bool.
From ConLeche Require Import AguaL AguaLCompilerWF AguaLHeapRestriction AguaLHeapEvaluation
  AguaLHeapUpdates AguaLHeapAtomic AguaLHeapCalls.
Import AguaLCompilerWF AguaLHeapRestriction AguaLHeapEvaluation AguaLHeapUpdates AguaLHeapAtomic AguaLHeapCalls.
Set Implicit Arguments.
Module AguaLHeapControl.
Theorem heap_step_eq t p k nl c : programWF t p=true -> HeapContinuation t p k ->
  forall s u,stmtWF p nl t c=true -> StateEq t s u -> ResultEq t (AguaL.step p k c s) (AguaL.step p k c u).
Proof.
  intros Program Continue; induction c; intros st ut WF Eq;
    try solve [eapply heap_atomic_eq; [reflexivity|exact WF|exact Eq]].
  - cbn [stmtWF] in WF; apply andb_true_iff in WF as [A B]; cbn [AguaL.step].
    eapply result_eq_bind; [apply IHc1; assumption|].
    intros signal a b New; destruct signal; [apply IHc2; assumption|apply result_eq_ok,New|apply result_eq_ok,New].
  - match goal with condition : AguaL.cond |- _ => rename condition into cond end.
    cbn [stmtWF] in WF; repeat rewrite andb_true_iff in WF; destruct WF as [[Cond A] B].
    cbn [AguaL.step]; rewrite (@heap_cond_eq t nl cond st ut Eq Cond).
    destruct (AguaL.evalC cond ut) as [[|]|err]; cbn [AguaL.bind]; [apply IHc1; assumption|apply IHc2; assumption|reflexivity].
  - match goal with condition : AguaL.cond |- _ => rename condition into cond end.
    pose proof WF as Whole; cbn [stmtWF] in WF; apply andb_true_iff in WF as [Cond Body].
    cbn [AguaL.step]; rewrite (@heap_cond_eq t nl cond st ut Eq Cond).
    destruct (AguaL.evalC cond ut) as [[|]|err]; cbn [AguaL.bind]; [|apply result_eq_ok,Eq|reflexivity].
    eapply result_eq_bind; [apply IHc; assumption|].
    intros signal a b New; destruct signal; [eapply Continue; [exact Whole|exact New]|apply result_eq_ok,New|apply result_eq_ok,New].
  - cbn [stmtWF] in WF; repeat rewrite andb_true_iff in WF; destruct WF as [[[_ _] Args] Found].
    cbn [AguaL.step]; rewrite (@heap_args_eq t nl l0 st ut Eq Args).
    destruct (AguaL.evalArgs l0 ut) as [vs|err]; cbn [AguaL.bind]; [|reflexivity].
    eapply result_eq_bind; [eapply heap_invoke_eq; eauto|].
    intros values a b New; apply result_eq_ok,state_set_locs,New.
Qed.
Print Assumptions heap_step_eq.
End AguaLHeapControl.
