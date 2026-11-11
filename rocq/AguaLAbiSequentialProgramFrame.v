(** The complete sequential entry retains selected external saved bytes
    through the real recursive compiler and return path. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout AguaL AguaLTable AguaLCompileProgram AguaLCompilerWF
  AguaLMinimumTableCheck AguaLPhysicalLayout AguaLPhysicalMemory AguaLTrampolineExit AguaLExternalMask
  AguaLTrampolineExitFrame AguaLTrampolineEnteringFrame AguaLProgramHeapFrame AguaLAbiExternalMask
  AguaLAbiLayout AguaLAbiWordLimits AguaLAbiSequential AguaLAbiSequentialCall AguaLAbiSequentialInput
  AguaLAbiSequentialExecute AguaLAbiSequentialProgram AguaLAbiSequentialExternal.
Import ListNotations X64Words X64 X64Parse X64Layout AguaLTable AguaLCompileProgram AguaLCompilerWF AguaLMinimumTableCheck
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLTrampolineExit AguaLExternalMask AguaLTrampolineExitFrame
  AguaLTrampolineEnteringFrame AguaLProgramHeapFrame AguaLAbiExternalMask AguaLAbiLayout AguaLAbiWordLimits
  AguaLAbiSequential AguaLAbiSequentialCall AguaLAbiSequentialInput AguaLAbiSequentialExecute AguaLAbiSequentialProgram AguaLAbiSequentialExternal.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLAbiSequentialProgramFrame.
Local Opaque Nat.pow abiSlot abiStack abiWords abiNeed abiFuelM.
Theorem seq_program_frame_correct program (h:Host program) t p entry fd entrySite programSite
    base size input n pins np sp target original mode plo phi out hdrf ctlf hw m P :
  abiTabOk t=true -> seqParamsOk t out hdrf ctlf hw=true -> programWF t p=true ->
  AguaL.lookup p entry=Some fd -> AguaL.nparams fd=0%nat -> minimumTableCheck t=true ->
  (mode<ng t)%nat -> (plo<ng t)%nat -> (phi<ng t)%nat ->
  Segment program entrySite (seqEntryCode t base mode plo phi out hdrf ctlf hw) ->
  Segment program programSite (compileProgram t p entry) -> SeqCall t base size sp target original ->
  MemRel (abiLayout t base input n pins np) m (dmem original) ->
  OutsideLayout (seqLayout t base out hdrf ctlf hw) P ->
  OutsideEntry (seqLayout t base out hdrf ctlf hw) sp P -> OutsideInitialization t (regs original) P ->
  Eventually (hostExecutable h)
    (ReturnedWith (seqLayout t base out hdrf ctlf hw) sp original target
      (AguaL.run p abiFuelM entry [] (seqMem m mode plo phi out hdrf ctlf hw (regs original RSI) (regs original RDX))) (MemoryOn P (dmem original)))
    (State original (labels (hostExecutable h) "ca_check_seq")).
Proof.
  intros Check Params WF Lookup Arity Minimum Mode Lo Hi Entry Program Call Memory Outside EntryOutside InitOutside.
  assert (At:nth_error program entrySite=Some (Label "ca_check_seq")).
  { replace entrySite with (entrySite+0)%nat by apply Nat.add_0_r; apply Entry; reflexivity. }
  rewrite (@labelAt program h entrySite "ca_check_seq" At).
  eapply seq_entry_execute; [exact Check|exact Params|exact Call|exact Mode|exact Lo|exact Hi|exact Memory|exact Entry|reflexivity|].
  intros ready Entered.
  eapply eventually_weaken with (P:=ReturnedWith (seqLayout t base out hdrf ctlf hw) sp ready target
    (AguaL.run p abiFuelM entry [] (seqMem m mode plo phi out hdrf ctlf hw (regs original RSI) (regs original RDX)))
    (MemoryOn P (dmem ready))).
  - intros final [Return Mask]; split.
    + eapply seq_returned_caller; eassumption.
    + eapply memory_on_trans; [eapply seq_entered_external; eassumption|exact Mask].
  - eapply compile_program_heap_frame_correct.
    + exact (seq_entered_layout _ _ _ _ _ _ _ _ _ _ _ _ _ Entered).
    + exact WF.
    + exact Lookup.
    + exact Program.
    + eapply seq_trampoline_input; [exact Check|exact Params|exact Call| | | |].
      * rewrite (seq_entered_table _ _ _ _ _ _ _ _ _ _ _ _ _ Entered); exact (seq_call_base _ _ _ _ _ _ Call).
      * apply (seq_entered_regs _ _ _ _ _ _ _ _ _ _ _ _ _ Entered); discriminate.
      * exact (seq_entered_descriptors _ _ _ _ _ _ _ _ _ _ _ _ _ Entered).
      * exact (seq_entered_caller _ _ _ _ _ _ _ _ _ _ _ _ _ Entered).
    + exact (seq_entered_memory _ _ _ _ _ _ _ _ _ _ _ _ _ Entered).
    + exact Arity.
    + exact Minimum.
    + cbn [seqLayout stackLow stackHigh]; pose proof abi_stack_value; lia.
    + rewrite (seq_entered_fuel _ _ _ _ _ _ _ _ _ _ _ _ _ Entered),abi_fuel_unsigned; reflexivity.
    + exact Outside.
    + exact EntryOutside.
Qed.
Print Assumptions seq_program_frame_correct.
End AguaLAbiSequentialProgramFrame.
