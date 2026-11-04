(** Observable external ABI postcondition and actual POP/RET execution.
    The status relates to L.run; all six System V saved registers and the
    original return address are restored by the proved instructions. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Layout X64ReturnHoare AguaLPhysicalLayout
  AguaLTrampolineFinish AguaLTrampolineOutcome AguaLCompilerOutcome AguaLTrampolineCaller.
Import X64Words X64 X64Layout X64ReturnHoare AguaLPhysicalLayout
  AguaLTrampolineFinish AguaLTrampolineOutcome AguaLCompilerOutcome AguaLTrampolineCaller.
Set Implicit Arguments.
Module AguaLTrampolineExit.
Record Returned G sp original r d : Prop := {
  returned_stack : regs d RSP=address (sp+8);
  returned_r15 : regs d R15=regs original R15;
  returned_rbx : regs d RBX=regs original RBX;
  returned_r12 : regs d R12=regs original R12;
  returned_r13 : regs d R13=regs original R13;
  returned_r14 : regs d R14=regs original R14;
  returned_rbp : regs d RBP=regs original RBP;
  returned_outcome : ProgramOutcome G r d
}.
Definition ReturnedAt G sp original target r s := pc s=target /\ Returned G sp original r (machine s).
Theorem finish_run prog (h:Host prog) G np sp original target r d site :
  np=entryArguments G -> (24<=sp)%nat -> CallerSaved G sp original target d -> ProgramOutcome G r d ->
  Segment prog site (finishCode (layoutTable G) np) ->
  Eventually (hostExecutable h) (ReturnedAt G sp original target r) (State d (addrOf h site)).
Proof.
  intros Count Space Saved Outcome Code.
  eapply (@finish_caller_outcome G np sp original target r d Count Space (caller_base Saved) (caller_words Saved) Outcome prog h site d);
    [exact Code|reflexivity|].
  intros u [_ [SP [V15 [VBX [V12 [V13 [V14 [VBP Result]]]]]]]]; apply Ev_done; split; [reflexivity|].
  constructor; assumption.
Qed.
Print Assumptions finish_run.
End AguaLTrampolineExit.
