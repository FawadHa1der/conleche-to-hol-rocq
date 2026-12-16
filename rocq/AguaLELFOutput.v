(** Sequential main CALL through a concrete puts or printf PLT entry. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Proofs X64CallHoare
  X64SetupStoreBytes X64NumericDecode X64NumericExecution X64ExecutionBound X64DecodeRM
  X64DecodeChecker X64MainMoves X64PrintGuard X64OutputExecution X64OutputSteps X64OutputBytes
  X64OutputCalls X64OutputDispatch X64OutputPaths
  X64ELFMapping X64ELFMainCall X64OutputFrame X64OutputReason X64OutputBoundary X64OutputReturn X64CompilerBin
  AguaLNumericChecker AguaLELFMainCall AguaLELFTailImage AguaLELFChecker AguaLELFVerdict
  AguaLELFWholeGuard AguaLELFWholeImage AguaLCheckerImage AguaLProcessStatus AguaLDriverErrorObservation AguaCheckerDriverAcceptance AguaLPendingDriver.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64Proofs X64CallHoare
  X64SetupStoreBytes X64NumericDecode X64NumericExecution X64ExecutionBound X64DecodeRM
  X64DecodeChecker X64MainMoves X64PrintGuard X64OutputExecution X64OutputSteps X64OutputBytes
  X64OutputCalls X64OutputDispatch X64OutputPaths
  X64ELFMapping X64ELFMainCall X64OutputFrame X64OutputReason X64OutputBoundary X64OutputReturn X64CompilerBin
  AguaLNumericChecker AguaLELFMainCall AguaLELFTailImage AguaLELFChecker AguaLELFVerdict
  AguaLELFWholeGuard AguaLELFWholeImage AguaLCheckerImage AguaLProcessStatus AguaLDriverErrorObservation AguaLPendingDriver.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLELFOutput.

Lemma class_tag x : checker_error_tag x = W (tag x).
Proof.
  change (W (Z.land (U x) (Z.ones 2)) = W (U x mod 4)).
  rewrite Z.land_ones by lia. reflexivity.
Qed.

Lemma class_status x :
  abortStatus (checker_error_tag x) =
    (if tag x =? 2 then 2 else if tag x =? 1 then 1 else 3).
Proof.
  rewrite class_tag. assert (Bound : 0 <= tag x < 4).
  { unfold tag. apply Z.mod_pos_bound. lia. }
  destruct (Z.eq_dec (tag x) 0) as [Zero|NotZero]; [rewrite Zero; exact abort_zero|].
  destruct (Z.eq_dec (tag x) 1) as [One|NotOne]; [rewrite One; exact abort_one|].
  destruct (Z.eq_dec (tag x) 2) as [Two|NotTwo]; [rewrite Two; exact abort_two|].
  assert (Three : tag x = 3) by lia. rewrite Three. vm_compute. reflexivity.
Qed.

Lemma output_status d e :
  regs e RDI = regs d RAX -> regs e RSI = regs d RDX ->
  expectedStatus e = exitCode d.
Proof.
  intros Arg Status. unfold expectedStatus,accepted,exitCode. rewrite Arg,Status,class_status.
  change acceptWord with checkerAccept.
  destruct (X64Words.eqb (regs d RDX) (W 0)) eqn:OK.
  - apply X64Words.eqb_spec in OK. rewrite OK.
    change (X64Words.eqb (W 0) (W 1)) with false. destruct (X64Words.eqb (regs d RAX) checkerAccept);
      reflexivity.
  - reflexivity.
Qed.

Local Opaque heapBase heapSize stackPointer checkerText filePins outputExecute numericExecute.

Definition OutputExecution image value input save d :=
  let pins := filePins image in
  let before := prior image 4194304 value heapBase heapSize inputBase stackPointer input
    (framed stackPointer save d) in
  let initial := callState before (returnPC 4194304) in
  exists bound, forall bits, exists steps final rest branch n out last,
    (steps <= bound)%nat /\ (n <= 25)%nat /\
    drive numericExecute (Datatypes.S steps) (State before (callPC 4194304)) bits =
      Some (final,rest) /\
    drive numericExecute (Datatypes.S steps+10+5) (State before (callPC 4194304)) bits =
      Some (branch,skip (skip rest)) /\
    drive outputExecute (Datatypes.S steps+10+5+n) (State before (callPC 4194304)) bits =
      Some (out,last) /\
    (pc branch = W (1499863+4194304) <->
      regs (machine final) RDX <> W 1 /\ CompletedPending input pins) /\
    CheckerReturn 4194304 heapBase heapSize inputBase (pinPointer 4194304) stackPointer
      input pins initial (returnPC 4194304) final /\
    Evidence heapBase inputBase (pinPointer 4194304) input pins (machine final) /\
    Exact input pins (machine final) /\
    regs (machine branch) RDI = regs (machine final) RAX /\
    regs (machine branch) RSI = regs (machine final) RDX /\
    expectedStatus (machine branch) = exitCode (machine final) /\
    Output 4194304 (machine branch) out /\
    regs (machine out) RSP = callSP (machine branch) /\
    load 8 (dmem (machine out)) (callSP (machine branch)) =
      Some (U (returnPoint 4194304 (machine branch))) /\
    (forall resumed target choices, LibraryReturn 4194304 out resumed target ->
      exists m e tail, (m <= 4)%nat /\
        drive outputExecute m resumed choices = Some (State e target,tail) /\
        regs e RAX = W (exitCode (machine final)) /\
        regs e RSP = add (add (regs (machine branch) RSP) (W 8)) (W 8) /\
        dmem e = dmem (machine resumed)).

Theorem whole_output image value input save d :
  GuardFile image checkerText -> FileAt image 1495731 outputText ->
  Z.of_nat (List.length input) <= 64110976827376 ->
  (List.length save = 48)%nat ->
  OutputExecution image value input save d.
Proof.
  intros FileOK Slice Space Saved.
  pose proof (whole_guard_status image value input save d FileOK Space Saved) as Guard.
  unfold GuardExecution in Guard. cbv beta zeta in Guard.
  unfold OutputExecution. cbv beta zeta.
  destruct Guard as [bound Run]. exists bound. intro bits.
  destruct (Run bits) as
    (steps & final & rest & after & branch & Limit & Check & _ & Reach & Accept & _ &
      _ & _ & _ & _ & _ & _ & Return & _ & EvidenceOK & Status & PC & Arg1 & Arg2 &
      Image & Slot & _).
  destruct (print_output image 4194304 branch (skip (skip rest)) PC Image Slot Slice)
    as (n & out & last & Cost & Send & Result).
  exists steps,final,rest,branch,n,out,last.
  split; [exact Limit|]. split; [exact Cost|]. split; [exact Check|]. split; [exact Reach|].
  split; [exact (drive_more _ _ _ _ _ _ _ _ _ (lift_drive _ _ _ _ Reach) Send)|].
  split; [exact Accept|]. split; [exact Return|]. split; [exact EvidenceOK|].
  split; [exact Status|]. split; [exact Arg1|]. split; [exact Arg2|].
  split; [exact (output_status _ _ Arg1 Arg2)|]. split; [exact Result|].
  destruct (next_return _ _ _ Result) as [Stack Address].
  split; [exact Stack|]. split; [exact Address|]. intros resumed target choices Library.
  rewrite <- (output_status _ _ Arg1 Arg2).
  exact (finish_output 4194304 (machine branch) out resumed target choices Result Library).
Qed.

End AguaLELFOutput.
Print Assumptions AguaLELFOutput.whole_output.
