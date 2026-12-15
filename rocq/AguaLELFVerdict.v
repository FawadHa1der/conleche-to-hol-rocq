(** Success and the two kinds of tagged failure, with a single witness
    for the actual byte execution. On exhaustion and class-zero errors
    we retain the weaker, unconditional result of the staged driver. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64ELFMapping X64ELFCall X64ELFContent
  X64ExecutionBound X64NumericExecution AguaLPhysicalMemory AguaLCheckerImage
  AguaL AguaLNumericChecker AguaLCheckerABIResult AguaLDriverPhases AguaLDriverPhaseHeap
  AguaLBufferCall AguaLELFChecker AguaCheckerDriverAcceptance
  AguaLPendingPhaseB AguaLPendingDriver AguaLELFPending AguaLPendingChecks
  AguaLDriverErrorObservation AguaLAbortClass AguaLDriverAbortClass AguaLPendingFailure.
Import X64Words X64 X64ELFMapping X64ELFCall X64ELFContent
  X64ExecutionBound X64NumericExecution AguaLPhysicalMemory AguaLCheckerImage
  AguaLNumericChecker AguaLCheckerABIResult AguaLBufferCall AguaLELFChecker
  AguaLDriverPhaseHeap AguaLPendingPhaseB AguaLPendingDriver AguaLELFPending
  AguaLPendingChecks AguaLDriverErrorObservation AguaLAbortClass AguaLDriverAbortClass AguaLPendingFailure.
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

End AguaLELFVerdict.
Print Assumptions AguaLELFVerdict.bytes_verdict.
