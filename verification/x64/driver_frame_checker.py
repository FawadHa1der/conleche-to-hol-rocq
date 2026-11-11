#!/usr/bin/env python3
"""Specialize both actual checker calls with preserved external byte masks."""
import argparse
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    header = '''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Frames AguaL AguaLTable
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLTrampolineExit AguaLTrampolineExitFrame AguaLTrampolineEnteringFrame
  AguaLExternalMask AguaLAbiLayout AguaLAbiCall AguaLAbiInitialHeap AguaLAbiExternalMask
  AguaLAbiModeCode AguaLAbiGlobalCell AguaLAbiStoreStep AguaLAbiModeFrame AguaLAbiDriverMask
  AguaLAbiSequential AguaLAbiSequentialCall AguaLAbiSequentialDriverFrame AguaLInlineFrame AguaLModeDispatch
  X64Artifact AguaCheckerTable AguaCheckerSourceProgram AguaCheckerInlinedProgram AguaCheckerInlinedPart005
  AguaCheckerWF AguaCheckerEntry AguaCheckerArtifactLink AguaCheckerInlineProgram
  AguaCheckerAbi AguaCheckerAbiLink AguaCheckerCallExecution AguaCheckerModeCode AguaCheckerModeSource
  AguaCheckerSequentialCode AguaCheckerSequentialLink.
Import ListNotations X64Words X64 X64Parse X64Layout X64Frames AguaLTable
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLTrampolineExit AguaLTrampolineExitFrame AguaLTrampolineEnteringFrame
  AguaLExternalMask AguaLAbiLayout AguaLAbiCall AguaLAbiInitialHeap AguaLAbiExternalMask
  AguaLAbiModeCode AguaLAbiGlobalCell AguaLAbiStoreStep AguaLAbiModeFrame AguaLAbiDriverMask
  AguaLAbiSequential AguaLAbiSequentialCall AguaLAbiSequentialDriverFrame AguaLInlineFrame AguaLModeDispatch.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque Nat.pow abiSlot abiStack abiWords abiNeed abiFuelM abiFuel.
'''
    sequential = header + '''(** Full actual second call, preserving the driver's two saved
    words. All separation is discharged by the original sequential ABI and
    the allocation size; no new input-buffer geometry is assumed. *)
Theorem checker_sequential_driver_frame (h:Host (code checkerFile)) base size input n pins np sp target original m :
  SeqCall checkerTable base size sp target original ->
  MemRel (abiLayout checkerTable base input n pins np) m (dmem original) ->
  (drvNeed checkerTable<=size)%nat ->
  Eventually (hostExecutable h)
    (ReturnedWith (seqLayout checkerTable base 240 241 242 132) sp original target
      (AguaL.run AguaCheckerSourceProgram abiFuel "check" []
        (seqMem m 8 9 11 240 241 242 132 (regs original RSI) (regs original RDX)))
      (MemoryOn (DriverSavedMask checkerTable base) (dmem original)))
    (State original (labels (hostExecutable h) "ca_check_seq")).
Proof.
  intros Call Memory Need; rewrite <-checker_source_fuel.
  eapply eventually_returned_frame_ref; [apply checker_inlined_run_ref|].
  destruct (checkerSeq_segment base) as [site Entry].
  destruct checker_compiled_program_segment as [programSite Program].
  destruct checker_sequential_globals as [Mode [Lo Hi]].
  eapply (@seq_driver_frame_correct (code checkerFile) h checkerTable AguaCheckerInlinedProgram "check"
    AguaCheckerInlinedFn0173 site programSite base size input n pins np sp target original
    8 9 11 240 241 242 132 m).
  - exact checker_abi_table_valid.
  - exact checker_sequential_parameters.
  - exact checker_program_wf.
  - exact checker_entry_lookup.
  - exact checker_entry_arity.
  - exact checker_minimum_valid.
  - exact Mode.
  - exact Lo.
  - exact Hi.
  - exact Entry.
  - exact Program.
  - exact Call.
  - exact Memory.
  - exact Need.
Qed.
Theorem checker_sequential_phase_b_frame (h:Host (code checkerFile)) base size input n pins np sp target original m :
  SeqCall checkerTable base size sp target original ->
  MemRel (abiLayout checkerTable base input n pins np) m (dmem original) ->
  (drvNeed checkerTable<=size)%nat ->
  Eventually (hostExecutable h)
    (ReturnedWith (seqLayout checkerTable base 240 241 242 132) sp original target
      (AguaL.mapResult firstResult (AguaL.run AguaCheckerSourceProgram abiFuelM "check_b" []
        (seqMem m 8 9 11 240 241 242 132 (regs original RSI) (regs original RDX))))
      (MemoryOn (DriverSavedMask checkerTable base) (dmem original)))
    (State original (labels (hostExecutable h) "ca_check_seq")).
Proof.
  intros Call Memory Need.
  assert (Dispatch:AguaL.run AguaCheckerSourceProgram abiFuel "check" []
    (seqMem m 8 9 11 240 241 242 132 (regs original RSI) (regs original RDX))=
    AguaL.mapResult firstResult (AguaL.run AguaCheckerSourceProgram abiFuelM "check_b" []
      (seqMem m 8 9 11 240 241 242 132 (regs original RSI) (regs original RDX)))).
  { rewrite <-checker_source_fuel; unfold seqMem; apply checker_mode2_dispatch. }
  rewrite <-Dispatch; eapply checker_sequential_driver_frame; eassumption.
Qed.
'''
    mode = header + '''(** Actual first-phase entry, retaining a physically excluded
    external byte mask through setup, the full checker and return. The
    driver discharges these exclusions from its caller/allocation bounds. *)
Theorem checker_mode_source_frame (h:Host (code checkerFile)) label value site
    base size inputPointer pinPointer sp input pins target original P :
  Segment (code checkerFile) site (modeCode label (W (Z.of_nat (abiNeed checkerTable)))
    (abiGlobalOffset checkerTable checkerMode) value) ->
  AbiCall base size inputPointer pinPointer sp input pins target original -> (abiNeed checkerTable<=size)%nat ->
  (Z.of_nat (List.length input)<halfModulus)%Z -> (Z.of_nat (List.length pins)<halfModulus)%Z ->
  OutsideLayout (abiLayout checkerTable base inputPointer (List.length input) pinPointer (List.length pins)) P ->
  OutsideEntry (abiLayout checkerTable base inputPointer (List.length input) pinPointer (List.length pins)) sp P ->
  OutsideInitialization checkerTable (regs original) P ->
  (forall q,P q -> ~region (setupAddress original (abiGlobalOffset checkerTable checkerMode)) 8 q) ->
  Eventually (hostExecutable h)
    (ReturnedWith (abiLayout checkerTable base inputPointer (List.length input) pinPointer (List.length pins)) sp original target
      (AguaL.run AguaCheckerSourceProgram abiFuel "check" []
        (AguaL.setGlobal (initialHeap checkerTable input pins) checkerMode value))
      (MemoryOn P (dmem original)))
    (State original (labels (hostExecutable h) label)).
Proof.
  intros Entry Call Need InputBound PinBound Outside EntryOutside InitOutside ModeOutside.
  rewrite <-checker_source_fuel.
  eapply eventually_returned_frame_ref; [apply checker_inlined_run_ref|].
  destruct checker_setup_segment as [setupSite Setup].
  destruct checker_compiled_program_segment as [programSite Program].
  eapply (@mode_program_frame_correct (code checkerFile) h checkerTable AguaCheckerInlinedProgram "check"
    AguaCheckerInlinedFn0173 label checkerMode value site setupSite programSite
    base size inputPointer pinPointer sp input pins target original P).
  - exact checker_abi_table_valid.
  - exact checker_abi_io_valid.
  - exact checker_program_wf.
  - exact checker_entry_lookup.
  - exact checker_entry_arity.
  - exact checker_minimum_valid.
  - exact checker_mode_in_range.
  - exact Entry.
  - exact Setup.
  - exact Program.
  - exact Call.
  - exact Need.
  - exact InputBound.
  - exact PinBound.
  - exact Outside.
  - exact EntryOutside.
  - exact InitOutside.
  - exact ModeOutside.
Qed.
'''
    (args.output / 'AguaCheckerSequentialDriverFrame.v').write_text(sequential)
    (args.output / 'AguaCheckerModeFrame.v').write_text(mode)
    print('Generated exact first/second checker call byte-frame obligations.')


if __name__ == '__main__':
    main()
