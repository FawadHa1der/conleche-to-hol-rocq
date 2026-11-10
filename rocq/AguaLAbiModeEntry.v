(** Nonadjacent entry and setup intervals compose through the artifact's
    actual ca_setup label. No control transfer is replaced by a primitive. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Layout AguaLAbiLayout AguaLAbiStub AguaLAbiHead
  AguaLAbiStores AguaLAbiStoreStep AguaLAbiStoreMemory AguaLAbiExecute AguaLAbiModeCode AguaLAbiModeSetup.
Import ListNotations X64Words X64 X64Parse X64Layout AguaLAbiLayout AguaLAbiStub AguaLAbiHead
  AguaLAbiStores AguaLAbiStoreStep AguaLAbiStoreMemory AguaLAbiExecute AguaLAbiModeCode AguaLAbiModeSetup.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLAbiModeEntry.
Local Opaque Nat.pow abiNeed.
Theorem mode_setup_at_label t program (h:Host program) entrySite setupSite label off value original K :
  Segment program entrySite (modeCode label (W (Z.of_nat (abiNeed t))) off value) ->
  Segment program setupSite (abiStub t) -> SetupFits t original -> SetupOwned 0 (abiVals t) original ->
  (exists old,load 8 (dmem original) (setupAddress original off)=Some old) ->
  (forall ready,ModeSetupEntered t off value original ready ->
    Eventually (hostExecutable h) K (State ready (labels (hostExecutable h) "ca_enter"))) ->
  Eventually (hostExecutable h) K (State original (labels (hostExecutable h) label)).
Proof.
  intros Entry Setup Fits Own Cell Next.
  assert (EntryAt:nth_error program entrySite=Some (Label label)).
  { replace entrySite with (entrySite+0)%nat by apply Nat.add_0_r; apply Entry; reflexivity. }
  assert (SetupAt:nth_error program setupSite=Some (Label abiSetupLabel)).
  { replace setupSite with (setupSite+0)%nat by apply Nat.add_0_r; apply Setup; reflexivity. }
  rewrite (@labelAt program h entrySite label EntryAt).
  eapply mode_entry_correct; [exact (proj1 Fits)|exact Cell|exact Entry|reflexivity|].
  intros written Written; rewrite (@labelAt program h setupSite abiSetupLabel SetupAt).
  eapply setup_execute_correct; [eapply mode_setup_fits; eassumption|eapply mode_setup_owned; eassumption|exact Setup|reflexivity|].
  intros ready Executed; apply Next; eapply mode_setup_fields; eassumption.
Qed.
Print Assumptions mode_setup_at_label.
End AguaLAbiModeEntry.
