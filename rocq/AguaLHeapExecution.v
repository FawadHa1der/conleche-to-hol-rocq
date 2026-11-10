(** Finite heap restriction preserves complete, fuel-indexed execution of
    every WF program, including recursive calls, loops and all failures. *)
From ConLeche Require Import AguaL AguaLCompilerWF AguaLHeapRestriction AguaLHeapCalls AguaLHeapControl.
Import AguaLCompilerWF AguaLHeapRestriction AguaLHeapCalls AguaLHeapControl.
Set Implicit Arguments.
Module AguaLHeapExecution.
Theorem heap_exec_eq t p fuel : programWF t p=true -> HeapContinuation t p (AguaL.exec p fuel).
Proof.
  intro Program; induction fuel as [|fuel IH]; intros nl c s u WF Eq; [reflexivity|].
  cbn [AguaL.exec]; eapply heap_step_eq; eauto.
Qed.
Theorem heap_run_eq t p fuel name args m n : programWF t p=true -> HeapEq t m n ->
  RunEq t (AguaL.run p fuel name args m) (AguaL.run p fuel name args n).
Proof.
  intros Program Heap; unfold AguaL.run.
  pose proof (@heap_invoke_eq t p (AguaL.exec p fuel) name args
    (AguaL.State m (AguaL.localsInit nil)) (AguaL.State n (AguaL.localsInit nil))
    Program (@heap_exec_eq t p fuel Program) ltac:(split; [exact Heap|reflexivity])) as Invoke.
  destruct (AguaL.invoke p (AguaL.exec p fuel) name args (AguaL.State m (AguaL.localsInit nil))) as [[vs s]|e],
    (AguaL.invoke p (AguaL.exec p fuel) name args (AguaL.State n (AguaL.localsInit nil))) as [[ws u]|f];
    cbn [ResultEq RunEq AguaL.bind] in *; try contradiction.
  - destruct Invoke as [<- [New _]]; split; [reflexivity|exact New].
  - exact Invoke.
Qed.
Theorem restricted_run_eq t p fuel name args m : programWF t p=true ->
  RunEq t (AguaL.run p fuel name args (restrictHeap t m)) (AguaL.run p fuel name args m).
Proof. intro Program; apply heap_run_eq; [exact Program|apply heap_eq_sym,restrict_equivalent]. Qed.
Print Assumptions restricted_run_eq.
End AguaLHeapExecution.
