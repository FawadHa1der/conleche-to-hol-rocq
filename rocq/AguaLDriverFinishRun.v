(** Full observable result of ca_drv_done, for either completed driver
    phase. The premises are concrete saved-word and caller-stack facts;
    PUSH and RET are executed by the established instruction proof. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Frames X64CallHoare
  AguaLCompilerLeaf AguaLPhysicalLayout AguaLTrampolineExit AguaLCompilerOutcome
  AguaLExternalMemoryFrame AguaLDriverRestore AguaLDriverFinish AguaLDriverFinishOutcome.
Import X64Words X64 X64Parse X64Layout X64Frames X64CallHoare
  AguaLCompilerLeaf AguaLPhysicalLayout AguaLTrampolineExit AguaLCompilerOutcome
  AguaLExternalMemoryFrame AguaLDriverRestore AguaLDriverFinish AguaLDriverFinishOutcome.
Set Implicit Arguments.
Module AguaLDriverFinishRun.
Theorem driver_finish_run prog (h:Host prog) G sp original d need target site r :
  LayoutOk G ->
  load 8 (dmem d) (addr (driverLocated d need) (slot RAX 8))=Some (U target) ->
  load 8 (dmem d) (addr (driverLocated d need) (slot RAX 0))=Some (U (regs original R15)) ->
  (exists old,load 8 (dmem d) (callSP d)=Some old) ->
  HeapDisjointAddresses G (region (callSP d) 8) ->
  regs d RSP=address (sp+8) ->
  regs d RBX=regs original RBX -> regs d R12=regs original R12 ->
  regs d R13=regs original R13 -> regs d R14=regs original R14 -> regs d RBP=regs original RBP ->
  ProgramOutcome G r d -> Segment prog site (driverFinishCode need) ->
  Eventually (hostExecutable h) (ReturnedAt G sp original target r) (State d (addrOf h site)).
Proof.
  intros Layout Target Saved Owned Safe Stack BX V12 V13 V14 BP Outcome Code.
  eapply driver_finish_correct; [exact Target|exact Saved|exact Owned|exact Code|reflexivity|].
  intros final ->; apply Ev_done; split; [reflexivity|constructor].
  - cbn [machine]; rewrite driver_finish_stack; exact Stack.
  - reflexivity.
  - exact BX.
  - exact V12.
  - exact V13.
  - exact V14.
  - exact BP.
  - apply driver_finish_outcome; assumption.
Qed.
Print Assumptions driver_finish_run.
End AguaLDriverFinishRun.
