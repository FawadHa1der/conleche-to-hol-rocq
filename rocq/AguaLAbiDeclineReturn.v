(** Resource rejection is the actual ABI status1 alternative, independent
    of the source program's outcome. It still returns to the real caller. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Layout AguaLPhysicalLayout AguaLProtectedFinish
  AguaLCompilerOutcome AguaLTrampolineExit AguaLAbiStub AguaLAbiHead AguaLAbiDecline.
Import ListNotations X64Words X64 X64Parse X64Layout AguaLPhysicalLayout AguaLProtectedFinish
  AguaLCompilerOutcome AguaLTrampolineExit AguaLAbiStub AguaLAbiHead AguaLAbiDecline.
Unset Implicit Arguments.
Module AguaLAbiDeclineReturn.
Theorem declined_program_outcome G sp original ready result : regs original RSP=address sp ->
  SetupDeclined original ready -> Returned G sp original result ready.
Proof.
  intros Stack Decline; constructor.
  - rewrite (declined_stack _ _ Decline),Stack,add_address_eight; reflexivity.
  - apply (declined_regs _ _ Decline); discriminate.
  - apply (declined_regs _ _ Decline); discriminate.
  - apply (declined_regs _ _ Decline); discriminate.
  - apply (declined_regs _ _ Decline); discriminate.
  - apply (declined_regs _ _ Decline); discriminate.
  - apply (declined_regs _ _ Decline); discriminate.
  - left; exact (declined_status _ _ Decline).
Qed.
Theorem setup_decline_at_label t program (h:Host program) site G sp original target result :
  Segment program site (abiStub t) -> ~SetupFits t original -> regs original RSP=address sp ->
  load 8 (dmem original) (regs original RSP)=Some (U target) ->
  Eventually (hostExecutable h) (ReturnedAt G sp original target result)
    (State original (labels (hostExecutable h) abiSetupLabel)).
Proof.
  intros Code Bad Stack Return; assert (At:nth_error program site=Some (Label abiSetupLabel)).
  { replace site with (site+0)%nat by apply Nat.add_0_r; apply Code; reflexivity. }
  rewrite (@labelAt program h site abiSetupLabel At).
  eapply setup_decline_return; [exact Bad|exact Return|exact Code|reflexivity|].
  intros ready Decline; apply Ev_done; split; [reflexivity|eapply declined_program_outcome; eassumption].
Qed.
Print Assumptions setup_decline_at_label.
End AguaLAbiDeclineReturn.
