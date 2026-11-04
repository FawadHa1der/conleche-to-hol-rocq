(** Actual insufficient-stack branch retains its precise RAX-only register
    frame. Unlike an unframed Exits judgment, it preserves caller memory
    and supports whole-function error continuations. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Parse X64Hoare X64RegFrame X64BranchHoare X64RegisterExit
  AguaLCompilerLeaf AguaLCompileContext AguaLCompileFunction AguaLFunctionAllocation AguaLFunctionTrees AguaLStackCheck AguaLGenGuardFrames
  AguaLFunctionPrologue AguaLProtectedMemory AguaLStatementPost.
Import ListNotations X64Words X64 X64Proofs X64Parse X64Hoare X64RegFrame X64BranchHoare X64RegisterExit
  AguaLCompilerLeaf AguaLCompileContext AguaLCompileFunction AguaLFunctionAllocation AguaLFunctionTrees AguaLStackCheck AguaLGenGuardFrames
  AguaLFunctionPrologue AguaLProtectedMemory AguaLStatementPost.
Set Implicit Arguments.
Module AguaLPrologueErrorFrames.
Theorem stack_check_error_frame c F d limit : load 8 (dmem d) (addr d (slot R15 8))=Some (U limit) ->
  (U (sub (regs d RSP) limit)<U (W (stackThreshold c F)))%Z ->
  RegExits (stackCheck c F) "ca_exhausted"%string (oneReg RAX) d.
Proof.
  intros Limit Lacking; change (RegExits
    (stackDistance++[Instruction (Cmp (Reg RAX) (Imm (stackThreshold c F)));Instruction (JumpIf CB "ca_exhausted")])
    "ca_exhausted"%string (oneReg RAX) d).
  eapply reg_exits_prefix; [apply stackDistance_correct,Limit|].
  intros u Distance; split; [exact (rv_frame Distance)|].
  eapply AguaLGenGuardFrames.guard_true_exits with (va:=regs u RAX) (vb:=W (stackThreshold c F)); [reflexivity|reflexivity|].
  rewrite cmp_unsigned_below,(rv_value Distance); apply Z.ltb_lt,Lacking.
Qed.
Theorem prologue_error_frame c stacks f fd d limit : frameless fd=false -> frameUnchecked c stacks f (functionFrame fd)=false ->
  load 8 (dmem d) (addr d (slot R15 8))=Some (U limit) ->
  (U (sub (regs d RSP) limit)<U (W (stackThreshold c (functionFrame fd))))%Z ->
  RegExits (functionPrologue c stacks f fd) "ca_exhausted"%string (oneReg RAX) d.
Proof.
  intros Framed Checked Limit Lacking; unfold functionPrologue; rewrite Framed,Checked.
  apply reg_exits_suffix; apply stack_check_error_frame with (limit:=limit); assumption.
Qed.
Theorem prologue_error_post G top c stacks f fd d limit : frameless fd=false -> frameUnchecked c stacks f (functionFrame fd)=false ->
  load 8 (dmem d) (addr d (slot R15 8))=Some (U limit) ->
  (U (sub (regs d RSP) limit)<U (W (stackThreshold c (functionFrame fd))))%Z ->
  BranchTriple (functionPrologue c stacks f fd) "ca_exhausted"%string true (fun u=>u=d) (fun u=>GPost G top d u).
Proof.
  intros Framed Checked Limit Lacking; eapply branch_weaken; [intros u Eq; exact Eq| |
    exact (@prologue_error_frame c stacks f fd d limit Framed Checked Limit Lacking)].
  intros u Frame; constructor.
  - apply (rf_regs Frame); unfold oneReg; discriminate.
  - rewrite (rf_memory Frame); apply pres_refl.
Qed.
Print Assumptions prologue_error_post.
End AguaLPrologueErrorFrames.
