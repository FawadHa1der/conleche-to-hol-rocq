(** The driver saves the caller's words and executes the first mode
    CALL. If a buffer length fails the signed setup test, the mode
    returns with RDX = 1. Error OutOfFuel in ReturnedWith makes the
    alternative OutcomeRel false. It says nothing about a source run. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Proofs X64Hoare
  X64CallHoare X64MemoryOwnership AguaL AguaLTable AguaLPhysicalLayout
  AguaLAbiLayout AguaLAbiCall AguaLAbiDescriptorValues AguaLAbiStub
  AguaLAbiHead AguaLAbiCallBounds AguaLAbiModeCode AguaLAbiGlobalCell
  AguaLAbiDriverMask AguaLAbiDriverEntryMask AguaLAbiModeDeclineFrame
  AguaLExternalMask AguaLTrampolineExitFrame AguaLDriverEntry AguaLDriverEntryCall
  AguaLDriverEntryMemory AguaLDriverFirstState AguaLDriverFirstCall.
Import ListNotations X64Words X64 X64Parse X64Layout X64Proofs X64Hoare
  X64CallHoare X64MemoryOwnership AguaLTable AguaLPhysicalLayout
  AguaLAbiLayout AguaLAbiCall AguaLAbiDescriptorValues AguaLAbiStub
  AguaLAbiHead AguaLAbiCallBounds AguaLAbiModeCode AguaLAbiGlobalCell
  AguaLAbiDriverMask AguaLAbiDriverEntryMask AguaLAbiModeDeclineFrame
  AguaLExternalMask AguaLTrampolineExitFrame AguaLDriverEntry AguaLDriverEntryCall
  AguaLDriverEntryMemory AguaLDriverFirstState AguaLDriverFirstCall.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLDriverRejectedEntry.
Local Opaque Nat.pow abiSlot abiNeed driverEntryReady driverFirstState.

Theorem driver_rejected_entry program (h : Host program) t label g value site entrySite setupSite
    base size ip pp sp input pins target original K :
  abiTabOk t = true -> (g < ng t)%nat ->
  Segment program site (driverEntryCode (address (abiNeed t))) ->
  Segment program (site + 7) [Instruction (Call label)] ->
  Segment program entrySite (modeCode label (address (abiNeed t)) (abiGlobalOffset t g) value) ->
  Segment program setupSite (abiStub t) ->
  AbiCall base size ip pp sp input pins target original -> (drvNeed t <= size)%nat ->
  ~ ((Z.of_nat (List.length input) < halfModulus)%Z /\
     (Z.of_nat (List.length pins) < halfModulus)%Z) ->
  (forall s, ReturnedWith (abiLayout t base ip (List.length input) pp (List.length pins)) sp
      (driverFirstState original (address (abiNeed t)) target (addrOf h (Datatypes.S (site + 7))))
      (addrOf h (Datatypes.S (site + 7)))
      (AguaL.Error AguaL.OutOfFuel)
      (MemoryOn (DriverSavedMask t base)
        (dmem (driverFirstState original (address (abiNeed t)) target
          (addrOf h (Datatypes.S (site + 7)))))) s ->
    Eventually (hostExecutable h) K s) ->
  Eventually (hostExecutable h) K (State original (addrOf h site)).
Proof.
  intros Check Gg Code Site Entry Setup Call Need Reject Continue.
  eapply (@driver_entry_from_call t base size ip pp sp input pins target original
    Call Need program h site original K); [exact Code|reflexivity|].
  intros ready ->. change (Eventually (hostExecutable h) K
    (State (driverEntryReady original (address (abiNeed t)) target) (addrOf h (site + 7)))).
  assert (Owned : exists old, load 8 (dmem (driverEntryReady original (address (abiNeed t)) target))
    (callSP (driverEntryReady original (address (abiNeed t)) target)) = Some old).
  { rewrite driver_first_call_address, (AguaLAbiCall.call_stack Call).
    eapply ownership_load.
    - exact (mask_owns (driver_entry_memory_frame t original base target
        (setup_register_base _ _ _ _ _ _ (call_registers Call)))).
    - exists (U target). exact (call_return Call). }
  destruct Owned as [old Owned].
  eapply ev_call; [eapply segment_instruction; exact Site|exact Owned|].
  change (Eventually (hostExecutable h) K
    (State (driverFirstState original (address (abiNeed t)) target
      (addrOf h (Datatypes.S (site + 7)))) (labels (hostExecutable h) label))).
  pose proof (driver_first_call t base size ip pp sp input pins target original
    (addrOf h (Datatypes.S (site + 7))) Call Need) as First.
  assert (Bad : ~ SetupFits t (driverFirstState original (address (abiNeed t)) target
      (addrOf h (Datatypes.S (site + 7))))).
  { intro Fits. apply Reject.
    exact (proj2 (abi_fits_call t _ _ _ _ _ _ _ _ _ Check First Fits)). }
  assert (Small : (abiNeed t <= size)%nat) by (unfold drvNeed in Need; lia).
  pose proof (abi_call_geometry t _ _ _ _ _ _ _ _ _ Call Small) as Geometry.
  pose proof (setup_register_base _ _ _ _ _ _ (call_registers First)) as Base.
  eapply eventually_trans; [|exact Continue].
  eapply (@mode_decline_frame program h t label g value entrySite setupSite
    base (abiNeed t) ip pp sp input pins (addrOf h (Datatypes.S (site + 7)))
    (driverFirstState original (address (abiNeed t)) target (addrOf h (Datatypes.S (site + 7))))
    (DriverSavedMask t base)).
  - exact Check.
  - exact Gg.
  - exact Entry.
  - exact Setup.
  - exact First.
  - apply Nat.le_refl.
  - exact Bad.
  - exact (driver_saved_outside_mode t base size ip (List.length input) pp (List.length pins)
      _ g Check Geometry Need Base Gg).
Qed.

End AguaLDriverRejectedEntry.
Print Assumptions AguaLDriverRejectedEntry.driver_rejected_entry.
