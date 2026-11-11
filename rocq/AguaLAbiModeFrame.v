(** Real mode-selected stage-A execution retains the external bytes
    required by the sequential driver, through setup, full compilation and
    return. Its extra premises are concrete write-set disjointness only. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Layout AguaL AguaLTable AguaLCompileProgram AguaLCompilerWF AguaLMinimumTableCheck
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLTrampolineExit AguaLProgramHeapCompiler
  AguaLAbiLayout AguaLAbiLayoutOk AguaLAbiStub AguaLAbiWordLimits AguaLAbiInitialHeap AguaLAbiDescriptorValues AguaLAbiMemoryFrame
  AguaLAbiCall AguaLAbiProgram AguaLAbiGlobalCell AguaLAbiModeCode AguaLAbiModeSetup AguaLAbiModeEntry
  AguaLAbiModeMemory AguaLAbiModeTrampoline AguaLAbiModeReturned AguaLExternalMask AguaLTrampolineExitFrame AguaLTrampolineEnteringFrame AguaLProgramHeapFrame AguaLAbiExternalMask AguaLAbiStoreStep X64Frames.
Import ListNotations X64Words X64 X64Layout AguaLTable AguaLCompileProgram AguaLCompilerWF AguaLMinimumTableCheck
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLTrampolineExit AguaLProgramHeapCompiler
  AguaLAbiLayout AguaLAbiLayoutOk AguaLAbiStub AguaLAbiWordLimits AguaLAbiInitialHeap AguaLAbiDescriptorValues AguaLAbiMemoryFrame
  AguaLAbiCall AguaLAbiProgram AguaLAbiGlobalCell AguaLAbiModeCode AguaLAbiModeSetup AguaLAbiModeEntry
  AguaLAbiModeMemory AguaLAbiModeTrampoline AguaLAbiModeReturned AguaLExternalMask AguaLTrampolineExitFrame AguaLTrampolineEnteringFrame AguaLProgramHeapFrame AguaLAbiExternalMask AguaLAbiStoreStep X64Frames.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLAbiModeFrame.
Local Opaque Nat.pow abiSlot abiStack abiWords abiNeed abiFuelM.
Theorem mode_program_frame_correct program (h:Host program) t p entry fd label g value entrySite setupSite programSite
    base size inputPointer pinPointer sp input pins target original P :
  abiTabOk t=true -> abiIO t=true -> programWF t p=true -> AguaL.lookup p entry=Some fd ->
  AguaL.nparams fd=0%nat -> minimumTableCheck t=true -> (g<ng t)%nat ->
  Segment program entrySite (modeCode label (W (Z.of_nat (abiNeed t))) (abiGlobalOffset t g) value) ->
  Segment program setupSite (abiStub t) -> Segment program programSite (compileProgram t p entry) ->
  AbiCall base size inputPointer pinPointer sp input pins target original -> (abiNeed t<=size)%nat ->
  (Z.of_nat (List.length input)<halfModulus)%Z -> (Z.of_nat (List.length pins)<halfModulus)%Z ->
  OutsideLayout (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins)) P ->
  OutsideEntry (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins)) sp P ->
  OutsideInitialization t (regs original) P ->
  (forall q,P q -> ~region (setupAddress original (abiGlobalOffset t g)) 8 q) ->
  Eventually (hostExecutable h)
    (ReturnedWith (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins)) sp original target
      (AguaL.run p abiFuelM entry [] (AguaL.setGlobal (initialHeap t input pins) g value)) (MemoryOn P (dmem original)))
    (State original (labels (hostExecutable h) label)).
Proof.
  intros Check IO WF Lookup Arity Minimum Gg EntryCode SetupCode ProgramCode Call Need InputBound PinBound Outside EntryOutside InitOutside ModeOutside.
  pose proof (abi_call_geometry t _ _ _ _ _ _ _ _ _ Call Need) as Geometry.
  eapply mode_setup_at_label; [exact EntryCode|exact SetupCode| | | |].
  - eapply abi_call_fits; eassumption.
  - eapply setup_owned_from_zero; [exact Check|exact Geometry|
      exact (setup_register_base _ _ _ _ _ _ (call_registers Call))|exact (call_zero Call)].
  - eapply abi_global_owned; [exact Check|exact Geometry|
      exact (setup_register_base _ _ _ _ _ _ (call_registers Call))|exact (call_zero Call)|exact Gg].
  - intros ready Ready; eapply eventually_weaken with (P:=ReturnedWith
      (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins)) sp ready target
      (AguaL.run p abiFuelM entry [] (AguaL.setGlobal (initialHeap t input pins) g value)) (MemoryOn P (dmem ready))).
    + intros final [Return Mask]; split.
      * eapply returned_mode_caller; eassumption.
      * eapply memory_on_trans; [eapply mode_setup_mask; eassumption|exact Mask].
    + eapply compile_program_heap_frame_correct; [eapply abi_layout_correct; eassumption|exact WF|exact Lookup|exact ProgramCode| | |exact Arity|exact Minimum|apply abi_stack_room| |exact Outside|exact EntryOutside].
      * eapply mode_trampoline_input; eassumption.
      * eapply mode_setup_represents; eassumption.
      * rewrite (mode_setup_fuel _ _ _ _ _ Ready),abi_fuel_unsigned; reflexivity.
Qed.
Print Assumptions mode_program_frame_correct.
End AguaLAbiModeFrame.
