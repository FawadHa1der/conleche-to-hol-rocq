(** Preserve the three actual resource guards on a non-declining return.
    The rejection lemma instantiates the same symbol and segment facts as
    the generated complete driver. Its OutOfFuel index forces status one
    by ProgramOutcome. It says nothing about whether L exhausted fuel. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat Arith.Compare_dec ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout AguaL AguaLTable
  AguaLPhysicalLayout AguaLTrampolineExit AguaLAbiLayout AguaLAbiCall AguaLAbiInitialHeap AguaLAbiSequential
  AguaLDriverProgram AguaLDriverTotalProgram AguaLDriverAfterFirst AguaLDriverSource AguaLDriverInline
  X64Artifact AguaCheckerTable AguaCheckerInlinedProgram AguaCheckerInlinedPart005 AguaCheckerSourceProgram
  AguaCheckerWF AguaCheckerEntry AguaCheckerArtifactLink AguaCheckerAbi AguaCheckerAbiLink
  AguaCheckerModeCode AguaCheckerModeLink AguaCheckerSequentialCode AguaCheckerSequentialLink
  AguaCheckerInlineProgram AguaCheckerCallExecution AguaCheckerCompleteDriverCode AguaCheckerCompleteDriverLink
  AguaLCompilerOutcome AguaLDriverRejectedProgram AguaCheckerCompleteDriverExecution.
Import ListNotations X64Words X64 X64Parse X64Layout AguaLTable
  AguaLPhysicalLayout AguaLTrampolineExit AguaLAbiLayout AguaLAbiCall AguaLAbiInitialHeap AguaLAbiSequential
  AguaLDriverProgram AguaLDriverTotalProgram AguaLDriverAfterFirst AguaLDriverSource AguaLDriverInline
  AguaLCompilerOutcome AguaLDriverRejectedProgram.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLCheckerGuarded.
Local Opaque checkerTable AguaCheckerInlinedProgram AguaCheckerSourceProgram abiNeed drvNeed abiFuel abiFuelM.
Local Opaque checkerDriverFirst checkerDriverResult.

Definition CheckerFits size (input pins : list byte) :=
  (drvNeed checkerTable <= size)%nat /\
  (Z.of_nat (List.length input) < halfModulus)%Z /\
  (Z.of_nat (List.length pins) < halfModulus)%Z.

Lemma checker_fits_dec size input pins : {CheckerFits size input pins} + {~ CheckerFits size input pins}.
Proof.
  unfold CheckerFits.
  destruct (le_dec (drvNeed checkerTable) size),
    (Z_lt_dec (Z.of_nat (List.length input)) halfModulus),
    (Z_lt_dec (Z.of_nat (List.length pins)) halfModulus); try (right; tauto); left; tauto.
Qed.

Lemma checker_rejected (h : Host (code checkerFile)) base size ip pp sp input pins target original :
  AbiCall base size ip pp sp input pins target original -> ~ CheckerFits size input pins ->
  Eventually (hostExecutable h)
    (ReturnedAt (abiLayout checkerTable base ip (List.length input) pp (List.length pins))
      sp original target (AguaL.Error AguaL.OutOfFuel))
    (State original (labels (hostExecutable h) "ca_start")).
Proof.
  intros Call Bad.
  destruct checker_complete_driver_segment as [start Whole].
  destruct checkerStartA0_segment as [firstSite First].
  destruct checker_setup_segment as [setupSite Setup].
  destruct (checkerSeq_segment base) as [secondSite Second].
  destruct checker_compiled_program_segment as [programSite Program].
  pose proof (checker_complete_driver_label h start 0 "ca_start" Whole checker_driver_start_label) as Start.
  replace (Datatypes.S (start+0)) with (start+1)%nat in Start by lia; rewrite Start.
  destruct checker_sequential_globals as [Mode [Lo Hi]].
  eapply (@driver_rejected_program (code checkerFile) h checkerTable AguaCheckerInlinedProgram "check" AguaCheckerInlinedFn0173
    (start+1) (start+32) (start+23) firstSite setupSite secondSite programSite "ca_drv_decline" "ca_drv_done" "ca_start_a0"
    base size ip pp sp input pins target original 8 9 11 240 241 242 132).
  - exact checker_abi_table_valid.
  - exact checker_abi_io_valid.
  - exact checker_sequential_parameters.
  - exact checker_program_wf.
  - exact checker_entry_lookup.
  - exact checker_entry_arity.
  - exact checker_minimum_valid.
  - exact checker_driver_result_count.
  - exact Mode.
  - exact Lo.
  - exact Hi.
  - apply checker_driver_guard_segment,Whole.
  - replace (start+1+3)%nat with (start+4)%nat by lia; apply checker_driver_entry_segment,Whole.
  - replace (start+1+3+7)%nat with (start+11)%nat by lia; apply checker_driver_first_call_segment,Whole.
  - replace (Datatypes.S (start+1+3+7)) with (start+12)%nat by lia; apply checker_driver_status_segment,Whole.
  - replace (Datatypes.S (start+1+3+7)+2)%nat with (start+14)%nat by lia; apply checker_driver_marker_segment,Whole.
  - replace (Datatypes.S (start+1+3+7)+5)%nat with (start+17)%nat by lia; apply checker_driver_next_segment,Whole.
  - replace (Datatypes.S (start+1+3+7)+5+4)%nat with (start+21)%nat by lia; apply checker_driver_second_call_segment,Whole.
  - exact First.
  - exact Setup.
  - exact Second.
  - exact Program.
  - apply checker_driver_finish_segment,Whole.
  - apply checker_driver_decline_segment,Whole.
  - replace (start+32)%nat with (Datatypes.S (start+31)) by lia.
    exact (checker_complete_driver_label h start 31 "ca_drv_decline" Whole checker_driver_decline_label).
  - replace (start+23)%nat with (Datatypes.S (start+22)) by lia.
    exact (checker_complete_driver_label h start 22 "ca_drv_done" Whole checker_driver_done_label).
  - replace (Datatypes.S (Datatypes.S (start+1+3+7)+5+4)) with (start+22)%nat by lia.
    replace (start+23)%nat with (Datatypes.S (start+22)) by lia; symmetry; apply labelSizeZero with (l:="ca_drv_done").
    apply Whole,checker_driver_done_label.
  - exact Call.
  - exact Bad.
Qed.

Theorem guarded_execution (h : Host (code checkerFile)) base size ip pp sp input pins target original :
  AbiCall base size ip pp sp input pins target original ->
  Eventually (hostExecutable h)
    (fun s =>
      ReturnedAt (DriverLayout (abiLayout checkerTable base ip (List.length input) pp (List.length pins))
        (seqLayout checkerTable base 240 241 242 132) (checkerDriverFirst input pins)) sp original target
        (checkerDriverResult input pins) s /\
      (regs (machine s) RDX <> W 1 -> CheckerFits size input pins))
    (State original (labels (hostExecutable h) "ca_start")).
Proof.
  intro Call. destruct (checker_fits_dec size input pins) as [Fits|Bad].
  - eapply eventually_weaken; [|exact (checker_driver_execution h _ _ _ _ _ _ _ _ _ Call)].
    intros s Returned. split; [exact Returned|now intros].
  - eapply eventually_weaken; [|exact (checker_rejected h _ _ _ _ _ _ _ _ _ Call Bad)].
    intros s [PC Return].
    assert (Decline : regs (machine s) RDX = W 1).
    { destruct (returned_outcome Return) as [Status|Impossible]; [exact Status|exact (False_rect _ Impossible)]. }
    split.
    + split; [exact PC|]. destruct Return as [Stack V15 BX V12 V13 V14 BP _].
      constructor; [exact Stack|exact V15|exact BX|exact V12|exact V13|exact V14|exact BP|].
      left. exact Decline.
    + intro Active. contradiction.
Qed.

End AguaLCheckerGuarded.
Print Assumptions AguaLCheckerGuarded.guarded_execution.
