(** The real ca_drv_done suffix restores the saved words, pushes the
    original destination, and executes RET. The return address is read
    from the actual byte store performed by PUSH. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Hoare X64CallHoare X64StackHoare
  X64ReturnHoare AguaLCompilerLeaf AguaLCompileExpr AguaLTrampolineFinish AguaLDriverRestore.
Import ListNotations X64Words X64 X64Parse X64Hoare X64CallHoare X64StackHoare
  X64ReturnHoare AguaLCompilerLeaf AguaLCompileExpr AguaLTrampolineFinish AguaLDriverRestore.
Set Implicit Arguments.
Module AguaLDriverFinish.
Definition driverFinishCode need := driverRestoreCode need++[Instruction (Push (RM (Reg RSI)));Instruction Ret].
Definition driverPushed d need target saved15 := callState (driverRestored d need target saved15) target.
Definition driverFinished d need target saved15 :=
  setReg (driverPushed d need target saved15) RSP (add (regs (driverPushed d need target saved15) RSP) (W 8)).
Theorem driver_finish_correct need d target saved15 :
  load 8 (dmem d) (addr (driverLocated d need) (slot RAX 8))=Some (U target) ->
  load 8 (dmem d) (addr (driverLocated d need) (slot RAX 0))=Some (U saved15) ->
  (exists old,load 8 (dmem d) (callSP d)=Some old) ->
  ReturnTriple (driverFinishCode need) target (fun u=>u=d)
    (fun u=>u=driverFinished d need target saved15).
Proof.
  intros Target Saved Owned; unfold driverFinishCode.
  eapply return_prefix_bind; [apply driver_restore_correct; [exact Target|exact Saved]|]; intros u ->.
  change (ReturnTriple ([Instruction (Push (RM (Reg RSI)))]++[Instruction Ret]) target
    (fun u=>u=driverRestored d need target saved15) (fun u=>u=driverFinished d need target saved15)).
  eapply return_prefix_bind; [apply push_instruction; [reflexivity|exact Owned]|]; intros u ->.
  apply return_exact,call_return_word.
Qed.
Theorem driver_finish_stack need d target saved15 :
  regs (driverFinished d need target saved15) RSP=regs d RSP.
Proof.
  unfold driverFinished; cbn [regs setReg]; rewrite putReg_same.
  unfold driverPushed; rewrite call_stack,call_return_stack; reflexivity.
Qed.
Theorem driver_finish_saved need d target saved15 :
  regs (driverFinished d need target saved15) R15=saved15 /\
  regs (driverFinished d need target saved15) RBX=regs d RBX /\
  regs (driverFinished d need target saved15) R12=regs d R12 /\
  regs (driverFinished d need target saved15) R13=regs d R13 /\
  regs (driverFinished d need target saved15) R14=regs d R14 /\
  regs (driverFinished d need target saved15) RBP=regs d RBP.
Proof. repeat split; reflexivity. Qed.
Print Assumptions driver_finish_correct.
End AguaLDriverFinish.
