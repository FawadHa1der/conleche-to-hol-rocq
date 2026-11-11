(** Both admitted and rejected buffer-length paths of the real mode entry.
    Only the physical incoming ABI and the exact saved-byte exclusions
    remain; ca_setup itself checks the signed buffer lengths. *)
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
From ConLeche Require Import AguaLAbiModeFrame AguaLAbiModeDeclineFrame AguaLAbiCallBounds.
Import AguaLAbiModeFrame AguaLAbiModeDeclineFrame AguaLAbiCallBounds.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLAbiModeTotalFrame.
Local Opaque Nat.pow abiSlot abiStack abiWords abiNeed abiFuelM.
Theorem mode_program_total_frame_correct program (h:Host program) t p entry fd label g value entrySite setupSite programSite
    base size inputPointer pinPointer sp input pins target original P :
  abiTabOk t=true -> abiIO t=true -> programWF t p=true -> AguaL.lookup p entry=Some fd ->
  AguaL.nparams fd=0%nat -> minimumTableCheck t=true -> (g<ng t)%nat ->
  Segment program entrySite (modeCode label (W (Z.of_nat (abiNeed t))) (abiGlobalOffset t g) value) ->
  Segment program setupSite (abiStub t) -> Segment program programSite (compileProgram t p entry) ->
  AbiCall base size inputPointer pinPointer sp input pins target original -> (abiNeed t<=size)%nat ->
  OutsideLayout (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins)) P ->
  OutsideEntry (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins)) sp P ->
  OutsideInitialization t (regs original) P ->
  (forall q,P q -> ~region (setupAddress original (abiGlobalOffset t g)) 8 q) ->
  Eventually (hostExecutable h)
    (ReturnedWith (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins)) sp original target
      (AguaL.run p abiFuelM entry [] (AguaL.setGlobal (initialHeap t input pins) g value)) (MemoryOn P (dmem original)))
    (State original (labels (hostExecutable h) label)).
Proof.
  intros Check IO WF Lookup Arity Minimum Gg EntryCode SetupCode ProgramCode Call Need Outside EntryOutside InitOutside ModeOutside.
  destruct (setup_fits_dec t original) as [Fits|Bad].
  - destruct (abi_fits_call t _ _ _ _ _ _ _ _ _ Check Call Fits) as [_ [InputBound PinBound]].
    eapply mode_program_frame_correct; eassumption.
  - eapply mode_decline_frame; eassumption.
Qed.
Print Assumptions mode_program_total_frame_correct.
End AguaLAbiModeTotalFrame.
