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
  AguaLELFMainCall AguaLELFMainImage X64MainMoves AguaLELFCallerImage AguaLProtectedChecker.
Import X64Words X64 X64ELFMapping X64ELFCall X64ELFContent
  X64ExecutionBound X64NumericExecution AguaLPhysicalMemory AguaLCheckerImage
  AguaLNumericChecker AguaLCheckerABIResult AguaLBufferCall AguaLELFChecker
  AguaLDriverPhaseHeap AguaLPendingPhaseB AguaLPendingDriver AguaLELFPending
  AguaLPendingChecks AguaLDriverErrorObservation AguaLAbortClass AguaLDriverAbortClass AguaLPendingFailure.
Import X64CallHoare X64ELFMainCall AguaLELFMainCall AguaLELFMainImage X64MainMoves AguaLELFCallerImage AguaLProtectedChecker.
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

End AguaLELFVerdict.
Print Assumptions AguaLELFVerdict.bytes_verdict.
Print Assumptions AguaLELFVerdict.bytes_status.
Print Assumptions AguaLELFVerdict.main_call_status.
