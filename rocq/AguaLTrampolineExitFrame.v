(** The actual finish POP/RET path also preserves any already-established
    predicate on external memory. Unlike ReturnedAt alone, this contract
    retains the bytes needed by the two-call sequential driver. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Layout X64ReturnHoare AguaLPhysicalLayout
  AguaLTrampolineFinish AguaLTrampolineOutcome AguaLCompilerOutcome AguaLTrampolineCaller
  AguaLTrampolineExit.
Import X64Words X64 X64Layout X64ReturnHoare AguaLPhysicalLayout
  AguaLTrampolineFinish AguaLTrampolineOutcome AguaLCompilerOutcome AguaLTrampolineCaller
  AguaLTrampolineExit.
Set Implicit Arguments.
Module AguaLTrampolineExitFrame.
Definition ReturnedWith G sp original target r (Q:memory->Prop) s :=
  ReturnedAt G sp original target r s /\ Q (dmem (machine s)).
Theorem finish_run_frame prog (h:Host prog) G np sp original target r d site (Q:memory->Prop) :
  np=entryArguments G -> (24<=sp)%nat -> CallerSaved G sp original target d -> ProgramOutcome G r d ->
  Segment prog site (finishCode (layoutTable G) np) -> Q (dmem d) ->
  Eventually (hostExecutable h) (ReturnedWith G sp original target r Q) (State d (addrOf h site)).
Proof.
  intros Count Space Saved Outcome Code Predicate.
  eapply (@finish_caller_outcome G np sp original target r d Count Space (caller_base Saved) (caller_words Saved) Outcome prog h site d);
    [exact Code|reflexivity|].
  intros u [Memory [SP [V15 [VBX [V12 [V13 [V14 [VBP Result]]]]]]]]; apply Ev_done.
  split; [split; [reflexivity|constructor; assumption]|cbn; rewrite Memory; exact Predicate].
Qed.
Print Assumptions finish_run_frame.
End AguaLTrampolineExitFrame.
