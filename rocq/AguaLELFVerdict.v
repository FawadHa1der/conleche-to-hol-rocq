(** Success and the two kinds of tagged failure, with a single witness
    for the actual byte execution. On exhaustion and class-zero errors
    we retain the weaker, unconditional result of the staged driver. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ELFMapping X64ELFCall X64ELFContent
  X64ExecutionBound X64NumericExecution AguaLPhysicalMemory AguaLCheckerImage
  AguaL AguaLNumericChecker AguaLCheckerABIResult AguaLDriverPhases AguaLDriverPhaseHeap
  AguaLBufferCall AguaLELFChecker AguaCheckerDriverAcceptance
  AguaLPendingPhaseB AguaLPendingDriver AguaLELFPending AguaLPendingChecks
  AguaLDriverErrorObservation AguaLAbortClass AguaLDriverAbortClass AguaLPendingFailure
  AguaLProcessStatus AguaLPendingFailedReads X64CallHoare X64ELFMainCall
  AguaLELFMainCall AguaLELFMainImage X64MainMoves AguaLELFCallerImage AguaLProtectedChecker
  X64MainTail AguaLELFTailImage AguaLProtectedPair AguaLPhysicalLayout
  AguaLTrampolineExit X64SetupStoreBytes X64Memory X64PrintGuard AguaLELFGuardImage.
Import X64Words X64 X64ELFMapping X64ELFCall X64ELFContent
  X64ExecutionBound X64NumericExecution AguaLPhysicalMemory AguaLCheckerImage
  AguaLNumericChecker AguaLCheckerABIResult AguaLBufferCall AguaLELFChecker
  AguaLDriverPhaseHeap AguaLPendingPhaseB AguaLPendingDriver AguaLELFPending
  AguaLPendingChecks AguaLDriverErrorObservation AguaLAbortClass AguaLDriverAbortClass AguaLPendingFailure.
Import X64CallHoare X64ELFMainCall AguaLELFMainCall AguaLELFMainImage X64MainMoves AguaLELFCallerImage AguaLProtectedChecker.
Import X64MainTail AguaLELFTailImage AguaLProtectedPair AguaLPhysicalLayout
  AguaLTrampolineExit X64SetupStoreBytes X64PrintGuard AguaLELFGuardImage.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFVerdict.

Definition Evidence base ip pp input pins d :=
  (regs d RDX = W 0 -> regs d RAX = checkerAccept ->
   exists m count last, Handoff input pins m count /\ PendingRun m count last /\
     Checks m count last /\ MemRel (returnLayout base ip pp input pins) last (dmem d)) /\
  (regs d RDX = W 2 ->
    Listed (regs d RAX) /\
    (checker_error_tag (regs d RAX) <> W 0 -> Tagged input pins (regs d RAX))).

Lemma explain base ip pp input pins d :
  AguaLDriverPhases.PhaseObservation input pins d ->
  Verdict base ip pp input pins d -> Evidence base ip pp input pins d.
Proof.
  intros Phase Result. split.
  - exact (machine_checks _ _ _ _ _ _ Result).
  - intro Status. pose proof (observe _ _ _ Phase Status) as Report.
    exact (conj (proj1 Report) (locate input pins _ Report)).
Qed.

Local Opaque checkerText heapBase heapSize stackPointer.
Theorem bytes_verdict other value input pins target d :
  Z.of_nat (List.length input) + Z.of_nat (List.length pins) <= 64110976827376 ->
  let initial := mapped (checkerFileBytes other checkerText) 4194304 value
    (prepared input pins target d) in
  exists bound, forall bits, exists steps final rest,
    (steps <= bound)%nat /\
    drive numericExecute steps (State initial (W (1675062 + 4194304))) bits = Some (final,rest) /\
    CheckerReturn 4194304 heapBase heapSize inputBase (pinBase input) stackPointer
      input pins initial target final /\
    DriverOutcome initial target input pins final /\
    AguaLDriverPhases.PhaseObservation input pins (machine final) /\
    Reply heapBase inputBase (pinBase input) input pins (machine final) /\
    Verdict heapBase inputBase (pinBase input) input pins (machine final) /\
    Evidence heapBase inputBase (pinBase input) input pins (machine final).
Proof.
  intro Space. destruct (bytes_pending other value input pins target d Space) as [bound Run].
  exists bound. intro bits.
  destruct (Run bits) as
    (steps & final & rest & Limit & Exec & Return & Outcome & Phase & Heap & Result).
  exists steps,final,rest. split; [exact Limit|]. split; [exact Exec|].
  split; [exact Return|]. split; [exact Outcome|]. split; [exact Phase|].
  split; [exact Heap|]. split; [exact Result|].
  exact (explain _ _ _ _ _ _ Phase Result).
Qed.

(** The process status here is the default harness's decision applied to
    the same returned register pair. No preservation of stdout is claimed. *)
Theorem bytes_status other value input pins target d :
  Z.of_nat (List.length input) + Z.of_nat (List.length pins) <= 64110976827376 ->
  let initial := mapped (checkerFileBytes other checkerText) 4194304 value
    (prepared input pins target d) in
  exists bound, forall bits, exists steps final rest,
    (steps <= bound)%nat /\
    drive numericExecute steps (State initial (W (1675062 + 4194304))) bits = Some (final,rest) /\
    CheckerReturn 4194304 heapBase heapSize inputBase (pinBase input) stackPointer
      input pins initial target final /\
    DriverOutcome initial target input pins final /\
    AguaLDriverPhases.PhaseObservation input pins (machine final) /\
    Reply heapBase inputBase (pinBase input) input pins (machine final) /\
    Verdict heapBase inputBase (pinBase input) input pins (machine final) /\
    Evidence heapBase inputBase (pinBase input) input pins (machine final) /\
    AguaLProcessStatus.Exact input pins (machine final) /\
    (forall t, t = 1 \/ t = 2 ->
      AguaLProcessStatus.exitCode (machine final) = t ->
      regs (machine final) RDX = W 2 /\
      checker_error_tag (regs (machine final) RAX) = W t /\
      (AguaLDriverPhases.phaseA input pins = AguaL.Error (AguaL.Aborted (regs (machine final) RAX)) \/
       AguaLPendingFailedReads.FailureTrace input pins (regs (machine final) RAX))).
Proof.
  intro Space. destruct (bytes_verdict other value input pins target d Space) as [bound Run].
  exists bound. intro bits.
  destruct (Run bits) as
    (steps & final & rest & Limit & Exec & Return & Outcome & Phase & Heap & Result & Explained).
  exists steps,final,rest. split; [exact Limit|]. split; [exact Exec|].
  split; [exact Return|]. split; [exact Outcome|]. split; [exact Phase|].
  split; [exact Heap|]. split; [exact Result|]. split; [exact Explained|].
  pose proof (AguaLProcessStatus.exact_status _ _ _ _ _ _ Phase Heap Result) as Exit.
  split; [exact Exit|]. intro t.
  exact (AguaLPendingFailedReads.process_origin _ _ _ t Phase Exit).
Qed.

(** Start at the sequential CALL in main with the pin data in the
    first PT_LOAD segment. The next two instructions use the
    real returned words. The process status remains a source-level model
    of print_verdict and the image bias is a witness layout. *)
Theorem main_call_status other value input pins d :
  Z.of_nat (List.length input) <= 64110976827376 ->
  Z.of_nat (List.length pins) = 1441908 ->
  let image := callerBytes other checkerText pins in
  let before := prior image 4194304 value heapBase heapSize inputBase stackPointer input d in
  let initial := callState before (returnPC 4194304) in
  exists bound, forall bits, exists steps final rest after,
    (steps <= bound)%nat /\
    drive numericExecute (Datatypes.S steps) (State before (callPC 4194304)) bits =
      Some (final,rest) /\
    drive numericExecute (Datatypes.S steps + 2) (State before (callPC 4194304)) bits =
      Some (after,rest) /\
    pc after = W (1499055 + 4194304) /\
    regs (machine after) RDI = regs (machine final) RAX /\
    regs (machine after) RSI = regs (machine final) RDX /\
    dmem (machine after) = dmem (machine final) /\
    CheckerReturn 4194304 heapBase heapSize inputBase (pinPointer 4194304) stackPointer
      input pins initial (returnPC 4194304) final /\
    DriverOutcome initial (returnPC 4194304) input pins final /\
    Evidence heapBase inputBase (pinPointer 4194304) input pins (machine final) /\
    AguaLProcessStatus.Exact input pins (machine final) /\
    (forall t, t = 1 \/ t = 2 ->
      AguaLProcessStatus.exitCode (machine final) = t ->
      regs (machine final) RDX = W 2 /\
      checker_error_tag (regs (machine final) RAX) = W t /\
      (AguaLDriverPhases.phaseA input pins = AguaL.Error (AguaL.Aborted (regs (machine final) RAX)) \/
       AguaLPendingFailedReads.FailureTrace input pins (regs (machine final) RAX))).
Proof.
  intros Space Length image before initial.
  assert (Above : 2642696 + 4194304 <= Z.of_nat heapBase) by (rewrite heap_address; lia).
  assert (Top : Z.of_nat (stackPointer + 8) < wordModulus).
  { rewrite Nat2Z.inj_add, stack_address. unfold wordModulus. lia. }
  assert (Room : (inputBase + List.length input + 24 <= stackPointer)%nat).
  { apply Nat2Z.inj_le. unfold inputBase.
    rewrite !Nat2Z.inj_add, heap_address, allocation_size, stack_address. lia. }
  pose proof (main_slices (putSlice 1494953 moves other) checkerText pins checker_extent Length)
    as Image.
  destruct (AguaLELFMainCall.prepare image checkerText pins 4194304 value
    heapBase heapSize inputBase stackPointer input d
    Image ltac:(lia) Above
    (Nat.le_refl _) Room Top) as [Step Text Apart Call].
  destruct (loaded_moves image checkerText pins 4194304 value heapBase heapSize
    inputBase stackPointer input d Image (caller_slice other checkerText pins Length)
    ltac:(lia) Above (Nat.le_refl _) Room Top) as [Moves Separate].
  pose proof (protected_checker 4194304 heapBase heapSize inputBase
    (pinPointer 4194304) stackPointer input pins (returnPC 4194304) initial
    (1499049 + 4194304) moves ltac:(lia) ltac:(unfold wordModulus; lia)
    Text Apart ltac:(lia) ltac:(rewrite moves_size; unfold wordModulus; lia)
    Moves Separate Call) as Term.
  destruct (terminates_execution _ _ _ Term) as [bound Run].
  exists bound. intro bits.
  destruct (Run bits) as (steps & final & rest & Limit & Exec & Return & Retained).
  pose proof (drive_call 4194304 before bits steps final rest (Step bits) Exec) as First.
  pose proof (driver_outcome _ _ _ _ _ _ _ _ _ _ _ Call Return) as Outcome.
  destruct (return_moves 4194304 _ _ _ _ _ First (proj1 Outcome) Retained)
    as (after & Next & PC & RDIWord & RSIWord & Frame).
  exists steps,final,rest,after. split; [exact Limit|]. split; [exact First|].
  split; [exact Next|]. split; [exact PC|]. split; [exact RDIWord|].
  split; [exact RSIWord|]. split; [exact Frame|]. split; [exact Return|]. split.
    + exact (driver_outcome _ _ _ _ _ _ _ _ _ _ _ Call Return).
    + pose proof (AguaLDriverPhases.phase_observation _ _ _ _ _ _ _ _ _ _ _ Return) as Phase.
      pose proof (checker_reply _ _ _ _ _ _ _ _ _ _ _ Return) as Heap.
      pose proof (verdict _ _ _ _ _ _ _ _ _ _ _ Return) as Result.
      split; [exact (explain _ _ _ _ _ _ Phase Result)|].
      pose proof (AguaLProcessStatus.exact_status _ _ _ _ _ _ Phase Heap Result) as Exit.
      split; [exact Exit|]. intro t.
      exact (AguaLPendingFailedReads.process_origin _ _ _ t Phase Exit).
Qed.

(** The six saved words are arbitrary bytes in the external caller frame.
    The proof starts after argument preparation and stops on entry to
    print_verdict. The exit code is a model of the source function. *)
Theorem main_tail_status other value input pins save d :
  Z.of_nat (List.length input) <= 64110976827376 ->
  Z.of_nat (List.length pins) = 1441908 ->
  (List.length save = 48)%nat ->
  let image := tailBytes other checkerText pins in
  let before := prior image 4194304 value heapBase heapSize inputBase stackPointer input (framed stackPointer save d) in
  let initial := callState before (returnPC 4194304) in
  exists bound, forall bits, exists steps final rest after,
    (steps <= bound)%nat /\
    drive numericExecute (Datatypes.S steps) (State before (callPC 4194304)) bits =
      Some (final,rest) /\
    drive numericExecute (Datatypes.S steps + 10) (State before (callPC 4194304)) bits =
      Some (after,rest) /\
    pc after = printPC 4194304 /\
    regs (machine after) RSP = address (stackPointer+384) /\
    regs (machine after) RDI = regs (machine final) RAX /\
    regs (machine after) RSI = regs (machine final) RDX /\
    dmem (machine after) = dmem (machine final) /\
    CheckerReturn 4194304 heapBase heapSize inputBase (pinPointer 4194304) stackPointer
      input pins initial (returnPC 4194304) final /\
    DriverOutcome initial (returnPC 4194304) input pins final /\
    Evidence heapBase inputBase (pinPointer 4194304) input pins (machine final) /\
    AguaLProcessStatus.Exact input pins (machine final) /\
    (forall t, t = 1 \/ t = 2 ->
      AguaLProcessStatus.exitCode (machine final) = t ->
      regs (machine final) RDX = W 2 /\
      checker_error_tag (regs (machine final) RAX) = W t /\
      (AguaLDriverPhases.phaseA input pins = AguaL.Error (AguaL.Aborted (regs (machine final) RAX)) \/
       AguaLPendingFailedReads.FailureTrace input pins (regs (machine final) RAX))).
Proof.
  intros Space Length Saved image before initial.
  assert (Above : 2642696 + 4194304 <= Z.of_nat heapBase) by (rewrite heap_address; lia).
  assert (Top : Z.of_nat (stackPointer + 8) < wordModulus).
  { rewrite Nat2Z.inj_add, stack_address. unfold wordModulus. lia. }
  assert (StackTop : Z.of_nat (stackPointer + 384) < wordModulus).
  { rewrite Nat2Z.inj_add, stack_address. unfold wordModulus. lia. }
  assert (Room : (inputBase + List.length input + 24 <= stackPointer)%nat).
  { apply Nat2Z.inj_le. unfold inputBase.
    rewrite !Nat2Z.inj_add, heap_address, allocation_size, stack_address. lia. }
  pose proof (main_slices (putSlice 1494953 continuation other) checkerText pins checker_extent Length)
    as Image.
  destruct (AguaLELFMainCall.prepare image checkerText pins 4194304 value
    heapBase heapSize inputBase stackPointer input (framed stackPointer save d)
    Image ltac:(lia) Above
    (Nat.le_refl _) Room Top) as [Step Text Apart Call].
  destruct (loaded_continuation image checkerText pins 4194304 value heapBase heapSize
    inputBase stackPointer input (framed stackPointer save d) Image (tail_slice other checkerText pins Length)
    ltac:(lia) Above (Nat.le_refl _) Room Top) as [Moves Separate].
  destruct (loaded_save image checkerText pins 4194304 value heapBase heapSize
    inputBase stackPointer input save d Image Saved ltac:(lia) Above
    (Nat.le_refl _) Room StackTop) as [SaveData SaveApart].
  pose proof (protected_pair 4194304 heapBase heapSize inputBase
    (pinPointer 4194304) stackPointer input pins (returnPC 4194304) initial
    (1499049 + 4194304) continuation (Z.of_nat (stackPointer+336)) save
    ltac:(lia) ltac:(unfold wordModulus; lia)
    Text Apart ltac:(lia) ltac:(rewrite continuation_size; unfold wordModulus; lia)
    Moves Separate ltac:(lia) ltac:(lia) SaveData SaveApart Call) as Term.
  destruct (terminates_execution _ _ _ Term) as [bound Run].
  exists bound. intro bits.
  destruct (Run bits) as (steps & final & rest & Limit & Exec & Return & Retained & SaveBytes).
  pose proof (drive_call 4194304 before bits steps final rest (Step bits) Exec) as First.
  pose proof (driver_outcome _ _ _ _ _ _ _ _ _ _ _ Call Return) as Outcome.
  pose proof (@returned_stack _ _ _ _ _ (proj2 (proj1 (proj2 (proj1 Return))))) as Stack.
  assert (Ret : final = State (machine final) (returnPC 4194304)).
  { rewrite <- (proj1 Outcome). destruct final. reflexivity. }
  assert (Read : Saves (dmem (machine final)) stackPointer).
  { intros k Range.
    destruct (nth_error save (k-(stackPointer+336))) as [b|] eqn:Cell.
    - exists b. specialize (SaveBytes _ b Cell).
      change (dmem (machine final) (X64Memory.offset (address (stackPointer+336))
        (k-(stackPointer+336))) = Some b) in SaveBytes.
      rewrite address_offset in SaveBytes.
      replace (stackPointer+336+(k-(stackPointer+336)))%nat with k in SaveBytes by lia.
      exact SaveBytes.
    - apply nth_error_None in Cell. lia. }
  destruct (tail_run 4194304 stackPointer (machine final) rest Retained Stack Read)
    as (next & RunTail & Frame & SP & RDIWord & RSIWord).
  exists steps, final, rest, (State next (printPC 4194304)).
  split; [exact Limit|]. split; [exact First|]. split.
  { rewrite Ret in First. exact (drive_more _ _ _ _ _ _ _ _ _ First RunTail). }
  split; [reflexivity|]. split; [exact SP|]. split; [exact RDIWord|].
  split; [exact RSIWord|]. split; [exact Frame|]. split; [exact Return|]. split.
    + exact (driver_outcome _ _ _ _ _ _ _ _ _ _ _ Call Return).
    + pose proof (AguaLDriverPhases.phase_observation _ _ _ _ _ _ _ _ _ _ _ Return) as Phase.
      pose proof (checker_reply _ _ _ _ _ _ _ _ _ _ _ Return) as Heap.
      pose proof (verdict _ _ _ _ _ _ _ _ _ _ _ Return) as Result.
      split; [exact (explain _ _ _ _ _ _ Phase Result)|].
      pose proof (AguaLProcessStatus.exact_status _ _ _ _ _ _ Phase Heap Result) as Exit.
      split; [exact Exit|]. intro t.
      exact (AguaLPendingFailedReads.process_origin _ _ _ t Phase Exit).
Qed.

(** The accept branch in print_verdict is taken exactly when the
    checker is live and the complete two-phase pending traversal succeeds.
    The execution ends immediately after JE, before either output path. *)
Theorem main_guard_status other value input pins save gap d :
  Z.of_nat (List.length input) <= 64110976827376 ->
  Z.of_nat (List.length pins) = 1441908 ->
  (List.length save = 48)%nat ->
  Z.of_nat (List.length gap) = 731 ->
  let image := guardBytes other checkerText pins gap in
  let before := prior image 4194304 value heapBase heapSize inputBase stackPointer input (framed stackPointer save d) in
  let initial := callState before (returnPC 4194304) in
  exists bound, forall bits, exists steps final rest after branch,
    (steps <= bound)%nat /\
    drive numericExecute (Datatypes.S steps) (State before (callPC 4194304)) bits =
      Some (final,rest) /\
    drive numericExecute (Datatypes.S steps + 10) (State before (callPC 4194304)) bits =
      Some (after,rest) /\
    drive numericExecute (Datatypes.S steps + 10 + 5) (State before (callPC 4194304)) bits =
      Some (branch,skip (skip rest)) /\
    (pc branch = W (1499863 + 4194304) <->
       regs (machine final) RDX <> W 1 /\ CompletedPending input pins) /\
    (pc branch <> W (1499863 + 4194304) -> pc branch = W (1499827 + 4194304)) /\
    regs (machine branch) RSP = address (stackPointer+376) /\
    pc after = printPC 4194304 /\
    regs (machine after) RSP = address (stackPointer+384) /\
    regs (machine after) RDI = regs (machine final) RAX /\
    regs (machine after) RSI = regs (machine final) RDX /\
    dmem (machine after) = dmem (machine final) /\
    CheckerReturn 4194304 heapBase heapSize inputBase (pinPointer 4194304) stackPointer
      input pins initial (returnPC 4194304) final /\
    DriverOutcome initial (returnPC 4194304) input pins final /\
    Evidence heapBase inputBase (pinPointer 4194304) input pins (machine final) /\
    AguaLProcessStatus.Exact input pins (machine final) /\
    (forall t, t = 1 \/ t = 2 ->
      AguaLProcessStatus.exitCode (machine final) = t ->
      regs (machine final) RDX = W 2 /\
      checker_error_tag (regs (machine final) RAX) = W t /\
      (AguaLDriverPhases.phaseA input pins = AguaL.Error (AguaL.Aborted (regs (machine final) RAX)) \/
       AguaLPendingFailedReads.FailureTrace input pins (regs (machine final) RAX))).
Proof.
  intros Space Length Saved Width image before initial.
  assert (Above : 2642696 + 4194304 <= Z.of_nat heapBase) by (rewrite heap_address; lia).
  assert (Top : Z.of_nat (stackPointer + 8) < wordModulus).
  { rewrite Nat2Z.inj_add, stack_address. unfold wordModulus. lia. }
  assert (StackTop : Z.of_nat (stackPointer + 384) < wordModulus).
  { rewrite Nat2Z.inj_add, stack_address. unfold wordModulus. lia. }
  assert (Room : (inputBase + List.length input + 24 <= stackPointer)%nat).
  { apply Nat2Z.inj_le. unfold inputBase.
    rewrite !Nat2Z.inj_add, heap_address, allocation_size, stack_address. lia. }
  pose proof (main_slices (putSlice 1494953 (entryWindow gap) other) checkerText pins checker_extent Length)
    as Image.
  destruct (AguaLELFMainCall.prepare image checkerText pins 4194304 value
    heapBase heapSize inputBase stackPointer input (framed stackPointer save d)
    Image ltac:(lia) Above
    (Nat.le_refl _) Room Top) as [Step Text Apart Call].
  destruct (loaded_guard image checkerText pins 4194304 value heapBase heapSize
    inputBase stackPointer input (framed stackPointer save d) gap Width Image (guard_slice other checkerText pins gap Width Length)
    ltac:(lia) Above (Nat.le_refl _) Room Top) as [Moves Separate].
  destruct (loaded_save image checkerText pins 4194304 value heapBase heapSize
    inputBase stackPointer input save d Image Saved ltac:(lia) Above
    (Nat.le_refl _) Room StackTop) as [SaveData SaveApart].
  pose proof (protected_pair 4194304 heapBase heapSize inputBase
    (pinPointer 4194304) stackPointer input pins (returnPC 4194304) initial
    (1499049 + 4194304) (entryWindow gap) (Z.of_nat (stackPointer+336)) save
    ltac:(lia) ltac:(unfold wordModulus; lia)
    Text Apart ltac:(lia) ltac:(rewrite (window_size gap Width); unfold wordModulus; lia)
    Moves Separate ltac:(lia) ltac:(lia) SaveData SaveApart Call) as Term.
  destruct (terminates_execution _ _ _ Term) as [bound Run].
  exists bound. intro bits.
  destruct (Run bits) as (steps & final & rest & Limit & Exec & Return & Retained & SaveBytes).
  pose proof (drive_call 4194304 before bits steps final rest (Step bits) Exec) as First.
  pose proof (driver_outcome _ _ _ _ _ _ _ _ _ _ _ Call Return) as Outcome.
  pose proof (@returned_stack _ _ _ _ _ (proj2 (proj1 (proj2 (proj1 Return))))) as Stack.
  assert (Ret : final = State (machine final) (returnPC 4194304)).
  { rewrite <- (proj1 Outcome). destruct final. reflexivity. }
  assert (Read : Saves (dmem (machine final)) stackPointer).
  { intros k Range.
    destruct (nth_error save (k-(stackPointer+336))) as [b|] eqn:Cell.
    - exists b. specialize (SaveBytes _ b Cell).
      change (dmem (machine final) (X64Memory.offset (address (stackPointer+336))
        (k-(stackPointer+336))) = Some b) in SaveBytes.
      rewrite address_offset in SaveBytes.
      replace (stackPointer+336+(k-(stackPointer+336)))%nat with k in SaveBytes by lia.
      exact SaveBytes.
    - apply nth_error_None in Cell. lia. }
  destruct (split_window 4194304 _ gap Width Retained) as [PostCall Guard].
  destruct (tail_run 4194304 stackPointer (machine final) rest PostCall Stack Read)
    as (next & RunTail & Frame & SP & RDIWord & RSIWord).
  assert (Through : drive numericExecute (Datatypes.S steps + 10)
    (State before (callPC 4194304)) bits = Some (State next (printPC 4194304),rest)).
  { rewrite Ret in First. exact (drive_more _ _ _ _ _ _ _ _ _ First RunTail). }
  rewrite <- Frame in Read, Guard.
  destruct (print_guard 4194304 stackPointer next rest ltac:(lia)
    ltac:(rewrite stack_address; lia) StackTop SP Read Guard)
    as (out & Gate & _ & _ & NewSP).
  exists steps, final, rest, (State next (printPC 4194304)),
    (State out (destination 4194304 (regs next RDI) (regs next RSI))).
  split; [exact Limit|]. split; [exact First|]. split; [exact Through|].
  split; [exact (drive_more _ _ _ _ _ _ _ _ _ Through Gate)|].
  split.
  { cbn [pc]. rewrite selects_accept, RDIWord, RSIWord.
    exact (register_accept _ _ _ _ _ _ _ _ _ _ _ Return). }
  split.
  { cbn [pc]. unfold destination. destruct (accepted (regs next RDI) (regs next RSI)).
    - intro Different. exact (False_rect _ (Different eq_refl)).
    - intros. reflexivity. }
  split; [exact NewSP|].
  split; [reflexivity|]. split; [exact SP|]. split; [exact RDIWord|].
  split; [exact RSIWord|]. split; [exact Frame|]. split; [exact Return|]. split.
    + exact (driver_outcome _ _ _ _ _ _ _ _ _ _ _ Call Return).
    + pose proof (AguaLDriverPhases.phase_observation _ _ _ _ _ _ _ _ _ _ _ Return) as Phase.
      pose proof (checker_reply _ _ _ _ _ _ _ _ _ _ _ Return) as Heap.
      pose proof (verdict _ _ _ _ _ _ _ _ _ _ _ Return) as Result.
      split; [exact (explain _ _ _ _ _ _ Phase Result)|].
      pose proof (AguaLProcessStatus.exact_status _ _ _ _ _ _ Phase Heap Result) as Exit.
      split; [exact Exit|]. intro t.
      exact (AguaLPendingFailedReads.process_origin _ _ _ t Phase Exit).
Qed.

End AguaLELFVerdict.
Print Assumptions AguaLELFVerdict.main_guard_status.
Print Assumptions AguaLELFVerdict.main_tail_status.
Print Assumptions AguaLELFVerdict.bytes_verdict.
Print Assumptions AguaLELFVerdict.bytes_status.
Print Assumptions AguaLELFVerdict.main_call_status.
