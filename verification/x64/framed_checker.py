#!/usr/bin/env python3
"""Carry concrete source-level checker execution with an external byte frame."""
import argparse
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    text = '''(** Exact compiled checker execution to the original source with
    an unchanged external byte mask. The exclusions are physical locations;
    no checker outcome or desired refinement is an input premise. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Layout AguaL AguaLTable
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLTrampolineInput AguaLTrampolineExit
  AguaLProgramHeapFrame AguaLExternalMask AguaLTrampolineEnteringFrame AguaLTrampolineExitFrame
  AguaLInlineFrame X64Artifact AguaCheckerTable AguaCheckerSourceProgram
  AguaCheckerInlinedProgram AguaCheckerInlinedPart005 AguaCheckerWF AguaCheckerEntry
  AguaCheckerArtifactLink AguaCheckerInlineProgram.
Import X64Words X64 X64Parse X64Layout AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLTrampolineInput AguaLTrampolineExit AguaLProgramHeapFrame AguaLExternalMask
  AguaLTrampolineEnteringFrame AguaLTrampolineExitFrame AguaLInlineFrame.
Open Scope string_scope.
Set Implicit Arguments.
Theorem checker_artifact_source_frame (h:Host (code checkerFile)) G fuel m vs sp original target P :
  layoutTable G=checkerTable -> LayoutOk G ->
  TrampolineInput G vs sp target original -> MemRel G m (dmem original) -> entryArguments G=0%nat ->
  (stackLow G+8<=stackHigh G)%nat -> (U (regs original RSI)<=Z.of_nat fuel)%Z ->
  OutsideLayout G P -> OutsideEntry G sp P ->
  Eventually (hostExecutable h)
    (ReturnedWith G sp original target (AguaL.run AguaCheckerSourceProgram (Datatypes.S fuel) "check" vs m)
      (MemoryOn P (dmem original)))
    (State original (labels (hostExecutable h) "ca_enter")).
Proof.
  intros Table Layout Input Memory Arity Room Fuel Outside EntryOutside.
  eapply eventually_returned_frame_ref; [apply checker_inlined_run_ref|].
  destruct checker_compiled_program_segment as [start Whole].
  eapply (@compile_program_heap_frame_correct (code checkerFile) h G AguaCheckerInlinedProgram "check" start
    AguaCheckerInlinedFn0173 fuel m vs sp original target P).
  - exact Layout.
  - rewrite Table; exact checker_program_wf.
  - exact checker_entry_lookup.
  - rewrite Table; exact Whole.
  - exact Input.
  - exact Memory.
  - rewrite checker_entry_arity,Arity; reflexivity.
  - rewrite Table; exact checker_minimum_valid.
  - exact Room.
  - exact Fuel.
  - exact Outside.
  - exact EntryOutside.
Qed.
'''
    (args.output / 'AguaCheckerSourceFrame.v').write_text(text)
    print('Generated source-level checker execution with concrete external memory preservation.')


if __name__ == '__main__':
    main()
