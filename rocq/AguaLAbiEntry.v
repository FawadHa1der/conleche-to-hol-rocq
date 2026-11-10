(** Execution begins at the actual ca_setup label in any proved containing
    artifact, then reaches ca_enter with the derived setup postcondition. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Layout
  AguaLPhysicalLayout AguaLAbiLayout AguaLAbiStub AguaLAbiHead AguaLAbiSetup
  AguaLAbiDescriptorValues AguaLAbiMemoryFrame AguaLAbiInitialHeap.
Import ListNotations X64Words X64 X64Parse X64Layout
  AguaLPhysicalLayout AguaLAbiLayout AguaLAbiStub AguaLAbiHead AguaLAbiSetup
  AguaLAbiDescriptorValues AguaLAbiMemoryFrame AguaLAbiInitialHeap.
Open Scope string_scope.
Set Implicit Arguments.
Module AguaLAbiEntry.
Theorem abi_setup_at_label t program (h:Host program) k original base size inputPointer pinPointer input pins K :
  Segment program k (abiStub t) -> abiTabOk t=true -> abiIO t=true -> SetupFits t original ->
  AbiGeom t base size inputPointer (List.length input) pinPointer (List.length pins) ->
  SetupRegisters (regs original) base inputPointer (List.length input) pinPointer (List.length pins) ->
  ZeroRegion (dmem original) base size ->
  (forall i b,nth_error input i=Some b -> dmem original (address (inputPointer+i))=Some b) ->
  (forall i b,nth_error pins i=Some b -> dmem original (address (pinPointer+i))=Some b) ->
  (forall ready,SetupEntered t base inputPointer pinPointer input pins original ready ->
    Eventually (hostExecutable h) K (State ready (labels (hostExecutable h) "ca_enter"))) ->
  Eventually (hostExecutable h) K (State original (labels (hostExecutable h) abiSetupLabel)).
Proof.
  intros Code Check IO Fits Geometry Registers Zero Input Pins Next.
  assert (At:nth_error program k=Some (Label abiSetupLabel)).
  { replace k with (k+0)%nat by apply Nat.add_0_r; apply Code; reflexivity. }
  rewrite (@labelAt program h k abiSetupLabel At).
  eapply (@abi_setup_correct t original base size inputPointer pinPointer input pins);
    [exact Check|exact IO|exact Fits|exact Geometry|exact Registers|exact Zero|exact Input|exact Pins|exact Code|reflexivity|exact Next].
Qed.
Print Assumptions abi_setup_at_label.
End AguaLAbiEntry.
