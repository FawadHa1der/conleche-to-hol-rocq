#!/usr/bin/env python3
"""Specialize the total sequential driver theorem to the actual checker artifact."""
import argparse
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    text = '''(** Actual ca_start execution to the original pre-inlining checker
    program. Every finite compiler, layout, ABI, instruction interval and
    label obligation is discharged; only the real external AbiCall remains. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout AguaL AguaLTable
  AguaLPhysicalLayout AguaLTrampolineExit AguaLAbiLayout AguaLAbiCall AguaLAbiInitialHeap AguaLAbiSequential
  AguaLDriverProgram AguaLDriverTotalProgram AguaLDriverAfterFirst AguaLDriverSource AguaLDriverInline
  X64Artifact AguaCheckerTable AguaCheckerInlinedProgram AguaCheckerInlinedPart005 AguaCheckerSourceProgram
  AguaCheckerWF AguaCheckerEntry AguaCheckerArtifactLink AguaCheckerAbi AguaCheckerAbiLink
  AguaCheckerModeCode AguaCheckerModeLink AguaCheckerSequentialCode AguaCheckerSequentialLink
  AguaCheckerInlineProgram AguaCheckerCallExecution AguaCheckerCompleteDriverCode AguaCheckerCompleteDriverLink.
Import ListNotations X64Words X64 X64Parse X64Layout AguaLTable
  AguaLPhysicalLayout AguaLTrampolineExit AguaLAbiLayout AguaLAbiCall AguaLAbiInitialHeap AguaLAbiSequential
  AguaLDriverProgram AguaLDriverTotalProgram AguaLDriverAfterFirst AguaLDriverSource AguaLDriverInline.
Open Scope string_scope.
Unset Implicit Arguments.
Lemma checker_driver_result_count : (0<nres checkerTable)%nat.
Proof. vm_compute; repeat constructor. Qed.
Definition checkerDriverFirst input pins := AguaL.run AguaCheckerSourceProgram abiFuel "check" []
  (AguaL.setGlobal (initialHeap checkerTable input pins) 8 (W 3)).
Definition checkerDriverSecond hi m := AguaL.run AguaCheckerSourceProgram abiFuel "check" []
  (seqMem m 8 9 11 240 241 242 132 (W 0) hi).
Definition checkerDriverResult input pins := DriverResult (checkerDriverFirst input pins) checkerDriverSecond.
Local Opaque checkerTable AguaCheckerInlinedProgram AguaCheckerSourceProgram abiNeed drvNeed abiFuel abiFuelM.
Lemma checker_complete_driver_label (h:Host (code checkerFile)) k off label :
  Segment (code checkerFile) k checkerDriverInstructions -> nth_error checkerDriverInstructions off=Some (Label label) ->
  labels (hostExecutable h) label=addrOf h (Datatypes.S (k+off)).
Proof.
  intros Whole At; pose proof (Whole off (Label label) At) as Located.
  rewrite (@labelAt _ h (k+off) label Located); symmetry; apply labelSizeZero with (l:=label),Located.
Qed.
Theorem checker_driver_execution (h:Host (code checkerFile)) base size ip pp sp input pins target original :
  AbiCall base size ip pp sp input pins target original ->
  Eventually (hostExecutable h)
    (ReturnedAt (DriverLayout (abiLayout checkerTable base ip (List.length input) pp (List.length pins))
      (seqLayout checkerTable base 240 241 242 132) (checkerDriverFirst input pins)) sp original target
      (checkerDriverResult input pins)) (State original (labels (hostExecutable h) "ca_start")).
Proof.
  intro Call; unfold checkerDriverResult.
  eapply (@driver_eventually_ref (hostExecutable h)
    (abiLayout checkerTable base ip (List.length input) pp (List.length pins))
    (seqLayout checkerTable base 240 241 242 132) sp original target
    (checkerDriverFirst input pins) (driverFirstRun checkerTable AguaCheckerInlinedProgram "check" 8 input pins)
    checkerDriverSecond (driverSecondSource AguaCheckerInlinedProgram "check" 8 9 11 240 241 242 132)).
  - unfold checkerDriverFirst,driverFirstRun; rewrite <-checker_source_fuel; apply checker_inlined_run_ref.
  - intros hi m; unfold checkerDriverSecond,driverSecondSource; rewrite <-checker_source_fuel; apply checker_inlined_run_ref.
  - destruct checker_complete_driver_segment as [start Whole].
    destruct checkerStartA0_segment as [firstSite First].
    destruct checker_setup_segment as [setupSite Setup].
    destruct (checkerSeq_segment base) as [secondSite Second].
    destruct checker_compiled_program_segment as [programSite Program].
    pose proof (checker_complete_driver_label h start 0 "ca_start" Whole checker_driver_start_label) as Start.
    replace (Datatypes.S (start+0)) with (start+1)%nat in Start by lia; rewrite Start.
    change (Eventually (hostExecutable h)
      (ReturnedAt (DriverLayout (abiLayout checkerTable base ip (List.length input) pp (List.length pins))
        (seqLayout checkerTable base 240 241 242 132) (driverFirstRun checkerTable AguaCheckerInlinedProgram "check" 8 input pins))
        sp original target (driverRun checkerTable AguaCheckerInlinedProgram "check" 8 9 11 240 241 242 132 input pins))
      (State original (addrOf h (start+1)))).
    destruct checker_sequential_globals as [Mode [Lo Hi]].
    eapply (@driver_program_correct (code checkerFile) h checkerTable AguaCheckerInlinedProgram "check" AguaCheckerInlinedFn0173
      (start+1) (start+32) (start+23) firstSite setupSite secondSite programSite "ca_drv_decline" "ca_drv_done" "ca_start_a0"
      base size ip pp sp input pins target original 8 9 11 240 241 242 132).
    + exact checker_abi_table_valid.
    + exact checker_abi_io_valid.
    + exact checker_sequential_parameters.
    + exact checker_program_wf.
    + exact checker_entry_lookup.
    + exact checker_entry_arity.
    + exact checker_minimum_valid.
    + exact checker_driver_result_count.
    + exact Mode.
    + exact Lo.
    + exact Hi.
    + apply checker_driver_guard_segment,Whole.
    + replace (start+1+3)%nat with (start+4)%nat by lia; apply checker_driver_entry_segment,Whole.
    + replace (start+1+3+7)%nat with (start+11)%nat by lia; apply checker_driver_first_call_segment,Whole.
    + replace (Datatypes.S (start+1+3+7)) with (start+12)%nat by lia; apply checker_driver_status_segment,Whole.
    + replace (Datatypes.S (start+1+3+7)+2)%nat with (start+14)%nat by lia; apply checker_driver_marker_segment,Whole.
    + replace (Datatypes.S (start+1+3+7)+5)%nat with (start+17)%nat by lia; apply checker_driver_next_segment,Whole.
    + replace (Datatypes.S (start+1+3+7)+5+4)%nat with (start+21)%nat by lia; apply checker_driver_second_call_segment,Whole.
    + exact First.
    + exact Setup.
    + exact Second.
    + exact Program.
    + apply checker_driver_finish_segment,Whole.
    + apply checker_driver_decline_segment,Whole.
    + replace (start+32)%nat with (Datatypes.S (start+31)) by lia.
      exact (checker_complete_driver_label h start 31 "ca_drv_decline" Whole checker_driver_decline_label).
    + replace (start+23)%nat with (Datatypes.S (start+22)) by lia.
      exact (checker_complete_driver_label h start 22 "ca_drv_done" Whole checker_driver_done_label).
    + replace (Datatypes.S (Datatypes.S (start+1+3+7)+5+4)) with (start+22)%nat by lia.
      replace (start+23)%nat with (Datatypes.S (start+22)) by lia; symmetry; apply labelSizeZero with (l:="ca_drv_done").
      apply Whole,checker_driver_done_label.
    + exact Call.
Qed.
'''
    (args.output / 'AguaCheckerCompleteDriverExecution.v').write_text(text)
    print('Generated actual ca_start execution to both original source checker runs.')


if __name__ == '__main__':
    main()
