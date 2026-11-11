(** Specialize the compiled first-phase frame contract to the driver's
    actual first call. Every saved-byte exclusion is derived from the
    original external ABI, including its additional sixteen-byte region. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Layout X64Frames AguaL AguaLTable
  AguaLCompileProgram AguaLCompilerWF AguaLMinimumTableCheck AguaLPhysicalLayout
  AguaLAbiLayout AguaLAbiCall AguaLAbiDescriptorValues AguaLAbiStub AguaLAbiInitialHeap
  AguaLAbiModeCode AguaLAbiGlobalCell AguaLAbiModeFrame AguaLAbiDriverMask AguaLAbiDriverEntryMask
  AguaLExternalMask AguaLTrampolineExitFrame AguaLDriverFirstState AguaLDriverFirstCall.
Import ListNotations X64Words X64 X64Layout X64Frames AguaLTable
  AguaLCompileProgram AguaLCompilerWF AguaLMinimumTableCheck AguaLPhysicalLayout
  AguaLAbiLayout AguaLAbiCall AguaLAbiDescriptorValues AguaLAbiStub AguaLAbiInitialHeap
  AguaLAbiModeCode AguaLAbiGlobalCell AguaLAbiModeFrame AguaLAbiDriverMask AguaLAbiDriverEntryMask
  AguaLExternalMask AguaLTrampolineExitFrame AguaLDriverFirstState AguaLDriverFirstCall.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLDriverFirstFrame.
Local Opaque Nat.pow abiSlot abiNeed abiFuelM driverFirstState.
Theorem driver_first_mode_frame program (h:Host program) t p entry fd label g value entrySite setupSite programSite
    base size ip pp sp input pins target original destination :
  abiTabOk t=true -> abiIO t=true -> programWF t p=true -> AguaL.lookup p entry=Some fd ->
  AguaL.nparams fd=0%nat -> minimumTableCheck t=true -> (g<ng t)%nat ->
  Segment program entrySite (modeCode label (address (abiNeed t)) (abiGlobalOffset t g) value) ->
  Segment program setupSite (abiStub t) -> Segment program programSite (compileProgram t p entry) ->
  AbiCall base size ip pp sp input pins target original -> (drvNeed t<=size)%nat ->
  (Z.of_nat (List.length input)<halfModulus)%Z -> (Z.of_nat (List.length pins)<halfModulus)%Z ->
  Eventually (hostExecutable h)
    (ReturnedWith (abiLayout t base ip (List.length input) pp (List.length pins)) sp
      (driverFirstState original (address (abiNeed t)) target destination) destination
      (AguaL.run p abiFuelM entry [] (AguaL.setGlobal (initialHeap t input pins) g value))
      (MemoryOn (DriverSavedMask t base)
        (dmem (driverFirstState original (address (abiNeed t)) target destination))))
    (State (driverFirstState original (address (abiNeed t)) target destination)
      (labels (hostExecutable h) label)).
Proof.
  intros Check IO WF Lookup Arity Minimum Gg Entry Setup Program Call Need InputBound PinBound.
  assert (Small:(abiNeed t<=size)%nat) by (unfold drvNeed in Need; lia).
  pose proof (abi_call_geometry t _ _ _ _ _ _ _ _ _ Call Small) as Geometry.
  pose proof (driver_first_call t base size ip pp sp input pins target original destination Call Need) as First.
  pose proof (setup_register_base _ _ _ _ _ _ (call_registers First)) as Base.
  eapply (@mode_program_frame_correct program h t p entry fd label g value entrySite setupSite programSite
    base (abiNeed t) ip pp sp input pins destination
    (driverFirstState original (address (abiNeed t)) target destination) (DriverSavedMask t base)).
  - exact Check.
  - exact IO.
  - exact WF.
  - exact Lookup.
  - exact Arity.
  - exact Minimum.
  - exact Gg.
  - exact Entry.
  - exact Setup.
  - exact Program.
  - exact First.
  - lia.
  - exact InputBound.
  - exact PinBound.
  - eapply driver_saved_outside_layout; eassumption.
  - exact (driver_saved_outside_entry t base size ip pp sp input pins target original Check Call Need).
  - eapply driver_saved_outside_initialization; eassumption.
  - eapply driver_saved_outside_mode; eassumption.
Qed.
Print Assumptions driver_first_mode_frame.
End AguaLDriverFirstFrame.
