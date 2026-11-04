(** Source definite-assignment equivalence transports function outcomes:
    signals/results, errors and heaps are preserved while unused locals
    may differ. This connects selective machine initialization to invoke. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import AguaL AguaLDefAssign AguaLDefAssignAgreement AguaLDefAssignEntry
  AguaLFunctionReturnContract AguaLStatementPost AguaLPhysicalMemory.
Import AguaLDefAssign AguaLDefAssignAgreement AguaLDefAssignEntry
  AguaLFunctionReturnContract AguaLStatementPost AguaLPhysicalMemory.
Set Implicit Arguments.
Module AguaLFunctionOutcome.
Definition HeapOutcome := Related (fun (_:AguaL.signal) s t=>AguaL.heap s=AguaL.heap t).
Lemma heap_outcome_ok R R' signal t : HeapOutcome R R' -> R'=AguaL.Ok (signal,t) ->
  exists s,R=AguaL.Ok (signal,s) /\ AguaL.heap s=AguaL.heap t.
Proof.
  intros Related Eq; subst R'; destruct R as [[r s]|e]; [|contradiction].
  destruct Related as [Eq Heap]; subst r; exists s; auto.
Qed.
Lemma heap_outcome_error R R' e : HeapOutcome R R' -> R'=AguaL.Error e -> R=AguaL.Error e.
Proof. intros Rel Eq; subst R'; destruct R as [[r s]|e']; [contradiction|]. cbn [HeapOutcome Related] in Rel; subst e'; reflexivity. Qed.
Theorem initialized_heap_outcome p n np nl body vs m s : (List.length vs<=np)%nat ->
  (forall x,In x (stmtRV body) -> (x<nl)%nat) -> Initialized np nl body vs m s ->
  HeapOutcome (AguaL.exec p n body (AguaL.State m (AguaL.localsInit vs))) (AguaL.exec p n body s).
Proof.
  intros Len Bounds Init; eapply related_map; [|exact (@initialized_exec p n np nl body vs m s Len Bounds Init)].
  intros signal s0 t0 [[Heap _] _]; exact Heap.
Qed.
Theorem function_exit_after_initialization G c F d u R R' prog h target K :
  SPost G F d u -> HeapOutcome R R' -> @FunctionExitConts G c F d R prog h target K ->
  FunctionExitConts G c F u R' h target K.
Proof.
  intros Post Relation Conts; constructor.
  - intros signal l' v Run Memory Returned Results.
    destruct (@heap_outcome_ok R R' signal l' Relation Run) as [old [Original Heap]].
    eapply function_return_success; [exact Conts|exact Original|rewrite Heap; exact Memory| |exact Results].
    eapply spost_trans_t; [exact Post|exact Returned].
  - intros e v Run Plain Failed; eapply function_return_error; [exact Conts| |exact Plain|].
    + eapply heap_outcome_error; [exact Relation|exact Run].
    + eapply spost_trans_g; [exact Post|exact Failed].
  - intros code v Run Failed Value; eapply function_return_abort; [exact Conts| | |exact Value].
    + eapply heap_outcome_error; [exact Relation|exact Run].
    + eapply spost_trans_g; [exact Post|exact Failed].
  - intros v Failed; eapply function_return_exhausted; [exact Conts|].
    eapply spost_trans_g; [exact Post|exact Failed].
Qed.
Print Assumptions function_exit_after_initialization.
End AguaLFunctionOutcome.
