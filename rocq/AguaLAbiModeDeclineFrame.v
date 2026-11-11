(** Actual mode entry followed by ca_setup's rejected guard and RET.
    Rejection produces resource status1 and preserves the driver mask;
    no successful buffer-length premise is required. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64FullFrame
  AguaLTable AguaLPhysicalLayout AguaLProtectedFinish AguaLCompilerOutcome AguaLTrampolineExit AguaLTrampolineExitFrame
  AguaLAbiLayout AguaLAbiCall AguaLAbiDescriptorValues AguaLAbiStub AguaLAbiHead AguaLAbiWordLimits AguaLAbiGlobalCell
  AguaLAbiModeCode AguaLAbiStoreStep AguaLAbiDecline AguaLAbiModeDeclineMemory AguaLExternalMask.
Import ListNotations X64Words X64 X64Parse X64Layout X64FullFrame
  AguaLTable AguaLPhysicalLayout AguaLProtectedFinish AguaLCompilerOutcome AguaLTrampolineExit AguaLTrampolineExitFrame
  AguaLAbiLayout AguaLAbiCall AguaLAbiDescriptorValues AguaLAbiStub AguaLAbiHead AguaLAbiWordLimits AguaLAbiGlobalCell
  AguaLAbiModeCode AguaLAbiStoreStep AguaLAbiDecline AguaLAbiModeDeclineMemory AguaLExternalMask.
Unset Implicit Arguments.
Module AguaLAbiModeDeclineFrame.
Local Opaque Nat.pow abiSlot abiNeed abiFuelM.
Lemma mode_declined_return G sp original written ready off value r :
  regs original RSP=address sp -> ModeEntered off value original written -> SetupDeclined written ready ->
  Returned G sp original r ready.
Proof.
  intros Stack Written Decline; constructor.
  - rewrite (declined_stack _ _ Decline),(full_regs (mode_frame _ _ _ _ Written) RSP) by discriminate.
    rewrite Stack,add_address_eight; reflexivity.
  - rewrite (declined_regs _ _ Decline) by discriminate; apply (full_regs (mode_frame _ _ _ _ Written)); discriminate.
  - rewrite (declined_regs _ _ Decline) by discriminate; apply (full_regs (mode_frame _ _ _ _ Written)); discriminate.
  - rewrite (declined_regs _ _ Decline) by discriminate; apply (full_regs (mode_frame _ _ _ _ Written)); discriminate.
  - rewrite (declined_regs _ _ Decline) by discriminate; apply (full_regs (mode_frame _ _ _ _ Written)); discriminate.
  - rewrite (declined_regs _ _ Decline) by discriminate; apply (full_regs (mode_frame _ _ _ _ Written)); discriminate.
  - rewrite (declined_regs _ _ Decline) by discriminate; apply (full_regs (mode_frame _ _ _ _ Written)); discriminate.
  - left; exact (declined_status _ _ Decline).
Qed.
Theorem mode_decline_frame program (h:Host program) t label g value entrySite setupSite
    base size ip pp sp input pins target original P G r :
  abiTabOk t=true -> (g<ng t)%nat ->
  Segment program entrySite (modeCode label (address (abiNeed t)) (abiGlobalOffset t g) value) ->
  Segment program setupSite (abiStub t) -> AbiCall base size ip pp sp input pins target original -> (abiNeed t<=size)%nat ->
  ~SetupFits t original -> (forall q,P q -> ~X64Frames.X64Frames.region (setupAddress original (abiGlobalOffset t g)) 8 q) ->
  Eventually (hostExecutable h) (ReturnedWith G sp original target r (MemoryOn P (dmem original)))
    (State original (labels (hostExecutable h) label)).
Proof.
  intros Check Gg Entry Setup Call Need Bad Outside.
  pose proof (abi_call_geometry t _ _ _ _ _ _ _ _ _ Call Need) as Geometry.
  assert (EntryAt:nth_error program entrySite=Some (Label label)).
  { replace entrySite with (entrySite+0)%nat by apply Nat.add_0_r; apply Entry; reflexivity. }
  assert (SetupAt:nth_error program setupSite=Some (Label abiSetupLabel)).
  { replace setupSite with (setupSite+0)%nat by apply Nat.add_0_r; apply Setup; reflexivity. }
  rewrite (@labelAt program h entrySite label EntryAt).
  eapply mode_entry_correct.
  - rewrite abi_need_unsigned by exact Check; rewrite (call_size Call),address_value by (pose proof (call_region_fit Call); lia); lia.
  - eapply abi_global_owned; [exact Check|exact Geometry|
      exact (setup_register_base _ _ _ _ _ _ (call_registers Call))|exact (call_zero Call)|exact Gg].
  - exact Entry.
  - reflexivity.
  - intros written Written; rewrite (@labelAt program h setupSite abiSetupLabel SetupAt).
    eapply setup_decline_return.
    + eapply mode_setup_bad; eassumption.
    + eapply mode_write_return; eassumption.
    + exact Setup.
    + reflexivity.
    + intros ready Decline; apply Ev_done; split.
      * split; [reflexivity|eapply mode_declined_return; [exact (call_stack Call)|exact Written|exact Decline]].
      * cbn [machine]; rewrite (declined_memory _ _ Decline); eapply mode_write_mask; eassumption.
Qed.
Print Assumptions mode_decline_frame.
End AguaLAbiModeDeclineFrame.
