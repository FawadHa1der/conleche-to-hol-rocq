(** All actual prologue variants: frameless, prechecked leaf allocation,
    and stack-limit checked allocation, including the real exhaustion edge. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Hoare X64RegFrame X64ExitHoare AguaLCompilerLeaf AguaLGenContract
  AguaLFunctionAllocation AguaLFunctionTrees AguaLCompileFunction AguaLStackFrames AguaLStackCheck.
Import ListNotations X64Words X64 X64Hoare X64RegFrame X64ExitHoare AguaLCompilerLeaf AguaLGenContract
  AguaLFunctionAllocation AguaLFunctionTrees AguaLCompileFunction AguaLStackFrames AguaLStackCheck.
Set Implicit Arguments.
Module AguaLFunctionPrologue.
Definition prologueRegisters := regUnion (oneReg RAX) (oneReg RSP).
Definition frameBase fd sp := if frameless fd then sp else sub sp (W (8*Z.of_nat (functionFrame fd))%Z).
Definition ProloguePre c stacks f fd d limit := if frameless fd then True else
  if frameUnchecked c stacks f (functionFrame fd) then True else
  load 8 (dmem d) (addr d (slot R15 8))=Some (U limit) /\
    (U (W (stackThreshold c (functionFrame fd)))<=U (sub (regs d RSP) limit))%Z.
Theorem functionPrologue_correct c stacks f fd d limit : ProloguePre c stacks f fd d limit ->
  Triple (functionPrologue c stacks f fd) (fun t=>t=d)
    (fun t=>RegValue prologueRegisters d t RSP (frameBase fd (regs d RSP))).
Proof.
  unfold ProloguePre,functionPrologue,frameBase; destruct (frameless fd) eqn:Frameless; intro P.
  - eapply triple_weaken with (Q:=fun t=>t=d); [intros t E; exact E| |apply triple_nil].
    intros t ->; constructor; [apply rf_refl|reflexivity].
  - destruct (frameUnchecked c stacks f (functionFrame fd)) eqn:Unchecked.
    + eapply triple_weaken; [intros t E; exact E| |apply allocateFrame_correct].
      intros t V; constructor; [eapply rf_weaken; [intros r R; right; exact R|exact (rv_frame V)]|exact (rv_value V)].
    + destruct P as [Limit Enough]; eapply triple_bind; [apply stackCheck_pass with (limit:=limit); assumption|].
      intros mid Checked; eapply triple_weaken; [intros t E; exact E| |apply allocateFrame_correct].
      intros t Allocated; constructor.
      * exact (rf_trans (rv_frame Checked) (rv_frame Allocated)).
      * rewrite (rv_value Allocated),(rf_regs (rv_frame Checked) RSP ltac:(unfold oneReg; discriminate)); reflexivity.
Qed.
Theorem functionPrologue_exhausted c stacks f fd d limit : frameless fd=false ->
  frameUnchecked c stacks f (functionFrame fd)=false ->
  load 8 (dmem d) (addr d (slot R15 8))=Some (U limit) ->
  (U (sub (regs d RSP) limit)<U (W (stackThreshold c (functionFrame fd))))%Z ->
  Exits (functionPrologue c stacks f fd) "ca_exhausted"%string (fun t=>t=d).
Proof.
  intros Frame Checked Limit Lacking; unfold functionPrologue; rewrite Frame,Checked.
  apply exits_suffix; apply stackCheck_exhausted with (limit:=limit); assumption.
Qed.
Print Assumptions functionPrologue_correct.
Print Assumptions functionPrologue_exhausted.
End AguaLFunctionPrologue.
