(** The actual finish path preserves success/error/exhaustion results while
    restoring the external caller, including table-backed result words. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ReturnHoare AguaLCompileContext AguaLPhysicalLayout
  AguaLTrampolineSaved AguaLTrampolineFinish AguaLProtectedFinish AguaLCompilerOutcome.
Import X64Words X64 X64ReturnHoare AguaLCompileContext AguaLPhysicalLayout
  AguaLTrampolineSaved AguaLTrampolineFinish AguaLProtectedFinish AguaLCompilerOutcome.
Set Implicit Arguments.
Module AguaLTrampolineOutcome.
Theorem finish_program_outcome G r d pointer v15 vbx v12 v13 v14 vbp : ProgramOutcome G r d ->
  ProgramOutcome G r (finishState d pointer v15 vbx v12 v13 v14 vbp).
Proof.
  intro Outcome; eapply program_outcome_frame with (d:=d); [reflexivity|reflexivity|reflexivity| |exact Outcome].
  intros [|[|[|[|[|i]]]]]; reflexivity.
Qed.
Theorem finish_caller_outcome G np sp original target r d : np=entryArguments G -> (24<=sp)%nat ->
  regs d RBP=address (sp-24) -> TrampolineSaved G sp original target (dmem d) -> ProgramOutcome G r d ->
  ReturnTriple (finishCode (layoutTable G) np) target (fun u=>u=d)
    (fun u=>dmem u=dmem d /\ regs u RSP=address (sp+8) /\ regs u R15=regs original R15 /\ regs u RBX=regs original RBX /\
      regs u R12=regs original R12 /\ regs u R13=regs original R13 /\ regs u R14=regs original R14 /\
      regs u RBP=regs original RBP /\ ProgramOutcome G r u).
Proof.
  intros Count Space BP Saves Outcome; eapply return_weaken; [intros u E; exact E| |eapply protected_finish; eassumption].
  intros u ->; pose proof (finish_values d (address (tableAddress G)) (regs original R15) (regs original RBX)
    (regs original R12) (regs original R13) (regs original R14) (regs original RBP)) as Values.
  rewrite BP,!add_address_eight in Values; replace (sp-24+8+8+8+8)%nat with (sp+8)%nat in Values by lia.
  destruct Values as [Memory [V15 [VBX [V12 [V13 [V14 [VBP [VAX [VDX SP]]]]]]]]].
  split; [exact Memory|split; [exact SP|split; [exact V15|split; [exact VBX|split; [exact V12|split; [exact V13|split; [exact V14|split; [exact VBP|]]]]]]]].
  apply finish_program_outcome,Outcome.
Qed.
Print Assumptions finish_caller_outcome.
End AguaLTrampolineOutcome.
