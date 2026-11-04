(** Assignment and Scan8 preserve the same shared memory invariant as heap
    stores, including writable-cell separation and declared array domains. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64Hoare X64ExitHoare AguaL AguaLBce AguaLTemps AguaLCompileContext AguaLCompileStmt
  AguaLCompilerWF AguaLStableBases AguaLSteadyRegisters AguaLCompiledAssignmentState AguaLCompiledScanState AguaLMemoryState.
Import ListNotations X64Hoare X64ExitHoare AguaLBce AguaLTemps AguaLCompileContext AguaLCompileStmt
  AguaLCompilerWF AguaLStableBases AguaLSteadyRegisters AguaLCompiledAssignmentState AguaLCompiledScanState AguaLMemoryState.
Set Implicit Arguments.
Module AguaLMemoryLocals.
Theorem memory_assignment c t path p fuel w l d budget x e : MemoryState c t w l d budget ->
  stmtWF p (localsCount c) t (AguaL.Assign x e)=true -> (tempsE e<=budget)%nat ->
  match AguaL.step p (AguaL.exec p fuel) (AguaL.Assign x e) l with
  | AguaL.Ok (signal,l')=>signal=AguaL.Normal /\ Triple (compileS c path (AguaL.Assign x e)) (fun u=>u=d)
      (fun u=>MemoryState (withFacts c (postF (boundsFacts c) (AguaL.Assign x e))) t w l' u budget /\ Steady c d u)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ Exits (compileS c path (AguaL.Assign x e)) "ca_error"%string (fun u=>u=d)
  end.
Proof.
  intros State WF Bound; pose proof (@compiled_assignment c t path p fuel w l d budget x e (memory_compiler State) WF Bound) as Correct.
  destruct (AguaL.step p (AguaL.exec p fuel) (AguaL.Assign x e) l) as [[signal l']|err] eqn:Step; [|exact Correct].
  destruct Correct as [Signal Correct]; split; [exact Signal|].
  eapply triple_weaken; [intros u Eq; exact Eq| |exact Correct].
  intros u [Compiler Bases]; split; [|exact Bases].
  eapply memory_post_state; [exact State|exact Compiler|exact (steady_bases Bases)|exact Step].
Qed.
Theorem memory_scan c t path p fuel w l d budget x s i e classes : MemoryState c t w l d budget ->
  stmtWF p (localsCount c) t (AguaL.Scan8 x s i e classes)=true ->
  match AguaL.step p (AguaL.exec p fuel) (AguaL.Scan8 x s i e classes) l with
  | AguaL.Ok (signal,l')=>signal=AguaL.Normal /\ Triple (compileS c path (AguaL.Scan8 x s i e classes)) (fun u=>u=d)
      (fun u=>MemoryState (withFacts c (postF (boundsFacts c) (AguaL.Scan8 x s i e classes))) t w l' u budget /\ Steady c d u)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ Exits (compileS c path (AguaL.Scan8 x s i e classes)) "ca_error"%string (fun u=>u=d)
  end.
Proof.
  intros State WF; pose proof (@compiled_scan c t path p fuel w l d budget x s i e classes (memory_compiler State) WF) as Correct.
  destruct (AguaL.step p (AguaL.exec p fuel) (AguaL.Scan8 x s i e classes) l) as [[signal l']|err] eqn:Step; [|exact Correct].
  destruct Correct as [Signal Correct]; split; [exact Signal|].
  eapply triple_weaken; [intros u Eq; exact Eq| |exact Correct].
  intros u [Compiler Bases]; split; [|exact Bases].
  eapply memory_post_state; [exact State|exact Compiler|exact (steady_bases Bases)|exact Step].
Qed.
Print Assumptions memory_assignment.
Print Assumptions memory_scan.
End AguaLMemoryLocals.
