(** The complete sequential entry retains selected external saved bytes
    through the real recursive compiler and return path. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout AguaL AguaLTable AguaLCompileProgram AguaLCompilerWF
  AguaLMinimumTableCheck AguaLPhysicalLayout AguaLPhysicalMemory AguaLTrampolineExit AguaLExternalMask
  AguaLTrampolineExitFrame AguaLTrampolineEnteringFrame AguaLProgramHeapFrame AguaLAbiExternalMask
  AguaLAbiLayout AguaLAbiWordLimits AguaLAbiSequential AguaLAbiSequentialCall AguaLAbiSequentialInput
  AguaLAbiSequentialExecute AguaLAbiSequentialProgram AguaLAbiSequentialExternal AguaLAbiSequentialProgramFrame
  AguaLAbiSequentialRegions AguaLAbiSequentialSaved AguaLAbiDriverMask AguaLAbiDriverEntryMask.
Import ListNotations X64Words X64 X64Parse X64Layout AguaLTable AguaLCompileProgram AguaLCompilerWF AguaLMinimumTableCheck
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLTrampolineExit AguaLExternalMask AguaLTrampolineExitFrame
  AguaLTrampolineEnteringFrame AguaLProgramHeapFrame AguaLAbiExternalMask AguaLAbiLayout AguaLAbiWordLimits
  AguaLAbiSequential AguaLAbiSequentialCall AguaLAbiSequentialInput AguaLAbiSequentialExecute AguaLAbiSequentialProgram AguaLAbiSequentialExternal AguaLAbiSequentialProgramFrame
  AguaLAbiSequentialRegions AguaLAbiSequentialSaved AguaLAbiDriverMask AguaLAbiDriverEntryMask.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLAbiSequentialDriverFrame.
Local Opaque Nat.pow abiSlot abiStack abiWords abiNeed abiFuelM.
Theorem seq_driver_frame_correct program (h:Host program) t p entry fd entrySite programSite
    base size input n pins np sp target original mode plo phi out hdrf ctlf hw m :
  abiTabOk t=true -> seqParamsOk t out hdrf ctlf hw=true -> programWF t p=true ->
  AguaL.lookup p entry=Some fd -> AguaL.nparams fd=0%nat -> minimumTableCheck t=true ->
  (mode<ng t)%nat -> (plo<ng t)%nat -> (phi<ng t)%nat ->
  Segment program entrySite (seqEntryCode t base mode plo phi out hdrf ctlf hw) ->
  Segment program programSite (compileProgram t p entry) -> SeqCall t base size sp target original ->
  MemRel (abiLayout t base input n pins np) m (dmem original) ->
  (drvNeed t<=size)%nat ->
  Eventually (hostExecutable h)
    (ReturnedWith (seqLayout t base out hdrf ctlf hw) sp original target
      (AguaL.run p abiFuelM entry [] (seqMem m mode plo phi out hdrf ctlf hw (regs original RSI) (regs original RDX))) (MemoryOn (DriverSavedMask t base) (dmem original)))
    (State original (labels (hostExecutable h) "ca_check_seq")).
Proof.
  intros Check Params WF Lookup Arity Minimum Mode Lo Hi Entry Program Call Memory Need.
  eapply seq_program_frame_correct; try eassumption.
  - eapply seq_driver_outside_layout; [exact Check|exact Params|exact Need|exact (seq_call_region_fit _ _ _ _ _ _ Call)].
  - eapply seq_driver_outside_entry; eassumption.
  - eapply driver_saved_outside_initialization with (input:=0%nat) (n:=0%nat) (pins:=0%nat) (np:=0%nat).
    + exact Check.
    + apply seq_empty_geometry; [exact (seq_call_need _ _ _ _ _ _ Call)|exact (seq_call_region_fit _ _ _ _ _ _ Call)].
    + exact Need.
    + exact (seq_call_base _ _ _ _ _ _ Call).
Qed.
Print Assumptions seq_driver_frame_correct.
End AguaLAbiSequentialDriverFrame.
