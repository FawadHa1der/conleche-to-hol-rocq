(** Execute the driver's real saves/POP and CALL into the fully compiled
    first phase. The continuation receives the compiler result and the
    preserved saved-byte mask at the actual instruction after CALL. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Proofs X64Hoare X64CallHoare X64MemoryOwnership
  AguaL AguaLTable AguaLCompileProgram AguaLCompilerWF AguaLMinimumTableCheck AguaLPhysicalLayout
  AguaLAbiLayout AguaLAbiCall AguaLAbiDescriptorValues AguaLAbiStub AguaLAbiInitialHeap
  AguaLAbiModeCode AguaLAbiGlobalCell AguaLAbiDriverMask AguaLExternalMask AguaLTrampolineExitFrame
  AguaLDriverEntry AguaLDriverEntryCall AguaLDriverEntryMemory AguaLDriverFirstState AguaLDriverFirstFrame.
Import ListNotations X64Words X64 X64Parse X64Layout X64Proofs X64Hoare X64CallHoare X64MemoryOwnership
  AguaLTable AguaLCompileProgram AguaLCompilerWF AguaLMinimumTableCheck AguaLPhysicalLayout
  AguaLAbiLayout AguaLAbiCall AguaLAbiDescriptorValues AguaLAbiStub AguaLAbiInitialHeap
  AguaLAbiModeCode AguaLAbiGlobalCell AguaLAbiDriverMask AguaLExternalMask AguaLTrampolineExitFrame
  AguaLDriverEntry AguaLDriverEntryCall AguaLDriverEntryMemory AguaLDriverFirstState AguaLDriverFirstFrame.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLDriverFirstExecution.
Local Opaque Nat.pow abiSlot abiNeed abiFuelM driverEntryReady driverFirstState.
Theorem driver_first_execution program (h:Host program) t p entry fd label g value site entrySite setupSite programSite
    base size ip pp sp input pins target original K :
  abiTabOk t=true -> abiIO t=true -> programWF t p=true -> AguaL.lookup p entry=Some fd ->
  AguaL.nparams fd=0%nat -> minimumTableCheck t=true -> (g<ng t)%nat ->
  Segment program site (driverEntryCode (address (abiNeed t))) ->
  Segment program (site+7) [Instruction (Call label)] ->
  Segment program entrySite (modeCode label (address (abiNeed t)) (abiGlobalOffset t g) value) ->
  Segment program setupSite (abiStub t) -> Segment program programSite (compileProgram t p entry) ->
  AbiCall base size ip pp sp input pins target original -> (drvNeed t<=size)%nat ->
  (Z.of_nat (List.length input)<halfModulus)%Z -> (Z.of_nat (List.length pins)<halfModulus)%Z ->
  (forall s,ReturnedWith (abiLayout t base ip (List.length input) pp (List.length pins)) sp
      (driverFirstState original (address (abiNeed t)) target (addrOf h (Datatypes.S (site+7))))
      (addrOf h (Datatypes.S (site+7)))
      (AguaL.run p abiFuelM entry [] (AguaL.setGlobal (initialHeap t input pins) g value))
      (MemoryOn (DriverSavedMask t base)
        (dmem (driverFirstState original (address (abiNeed t)) target (addrOf h (Datatypes.S (site+7)))))) s ->
    Eventually (hostExecutable h) K s) ->
  Eventually (hostExecutable h) K (State original (addrOf h site)).
Proof.
  intros Check IO WF Lookup Arity Minimum Gg Code Site Entry Setup Program Call Need InputBound PinBound Continue.
  eapply (@driver_entry_from_call t base size ip pp sp input pins target original Call Need program h site original K);
    [exact Code|reflexivity|].
  intros ready ->; change (Eventually (hostExecutable h) K
    (State (driverEntryReady original (address (abiNeed t)) target) (addrOf h (site+7)))).
  assert (Owned:exists old,load 8 (dmem (driverEntryReady original (address (abiNeed t)) target))
    (callSP (driverEntryReady original (address (abiNeed t)) target))=Some old).
  { rewrite driver_first_call_address,(AguaLAbiCall.call_stack Call).
    eapply ownership_load.
    - exact (mask_owns (driver_entry_memory_frame t original base target
        (setup_register_base _ _ _ _ _ _ (call_registers Call)))).
    - exists (U target); exact (call_return Call). }
  destruct Owned as [old Owned].
  eapply ev_call; [eapply segment_instruction; exact Site|exact Owned|].
  change (Eventually (hostExecutable h) K
      (State (driverFirstState original (address (abiNeed t)) target (addrOf h (Datatypes.S (site+7))))
        (labels (hostExecutable h) label))).
    eapply eventually_trans; [|exact Continue].
    eapply driver_first_mode_frame; eassumption.
Qed.
Print Assumptions driver_first_execution.
End AguaLDriverFirstExecution.
