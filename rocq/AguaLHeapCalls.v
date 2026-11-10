(** A call carries heap equivalence into the real callee and restores each
    caller's locals afterward. Function WF comes from actual program lookup. *)
From ConLeche Require Import AguaL AguaLCompilerWF AguaLWFProgram AguaLHeapRestriction.
Import AguaLCompilerWF AguaLWFProgram AguaLHeapRestriction.
Set Implicit Arguments.
Module AguaLHeapCalls.
Definition HeapContinuation t p (k:AguaL.stmt->AguaL.state->AguaL.result (AguaL.signal*AguaL.state)) := forall nl c s u,stmtWF p nl t c=true -> StateEq t s u ->
  ResultEq t (k c s) (k c u).
Theorem heap_invoke_eq t p k name args s u : programWF t p=true -> HeapContinuation t p k -> StateEq t s u ->
  ResultEq t (AguaL.invoke p k name args s) (AguaL.invoke p k name args u).
Proof.
  intros WF Continue [Heap Locals]; unfold AguaL.invoke; destruct (AguaL.lookup p name) as [fd|] eqn:Found; [|reflexivity].
  pose proof (proj1 (proj2 (@functionWF_parts p t fd (@programWF_lookup t p name fd WF Found)))) as Body.
  pose proof (Continue (AguaL.nlocals fd) (AguaL.body fd)
    (AguaL.State (AguaL.heap s) (AguaL.localsInit args)) (AguaL.State (AguaL.heap u) (AguaL.localsInit args))
    Body ltac:(split; [exact Heap|reflexivity])) as Run.
  destruct (k (AguaL.body fd) (AguaL.State (AguaL.heap s) (AguaL.localsInit args))) as [[a s']|e],
    (k (AguaL.body fd) (AguaL.State (AguaL.heap u) (AguaL.localsInit args))) as [[b u']|f];
    cbn [ResultEq AguaL.bind] in *; try contradiction.
  - destruct Run as [<- [New _]]; split; [reflexivity|split; assumption].
  - subst f; reflexivity.
Qed.
Print Assumptions heap_invoke_eq.
End AguaLHeapCalls.
