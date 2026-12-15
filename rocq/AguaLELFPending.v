(** Specialize the loaded byte image to the verified pending dispatch.
    The consumed choice stream, return point and memory witness all
    refer to the same physical run. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64ELFMapping X64ELFCall X64ELFContent
  X64ExecutionBound X64NumericExecution AguaLPhysicalMemory AguaLCheckerImage
  AguaL AguaLNumericChecker AguaLCheckerABIResult AguaLDriverPhases AguaLDriverPhaseHeap
  AguaLBufferCall AguaLELFChecker AguaCheckerDriverAcceptance
  AguaLPendingPhaseB AguaLPendingDriver.
Import ListNotations X64Words X64 X64ELFMapping X64ELFCall X64ELFContent
  X64ExecutionBound X64NumericExecution AguaLPhysicalMemory AguaLCheckerImage
  AguaLNumericChecker AguaLCheckerABIResult AguaLBufferCall AguaLELFChecker
  AguaLDriverPhaseHeap AguaLPendingPhaseB AguaLPendingDriver.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFPending.

Definition Verdict base ip pp input pins d :=
  ((regs d RDX = W 0 /\ regs d RAX = checkerAccept) <->
   (regs d RDX <> W 1 /\ CompletedPending input pins)) /\
  (regs d RDX = W 0 ->
   (regs d RAX = W 1 /\ exists last,
     AguaLDriverPhases.phaseA input pins = AguaL.Ok ([W 1],last) /\
     MemRel (returnLayout base ip pp input pins) last (dmem d)) \/
   (regs d RAX = checkerAccept /\ exists m n last,
     Handoff input pins m n /\ PendingRun m n last /\
     MemRel (returnLayout base ip pp input pins) last (dmem d))).

Theorem verdict bias base size ip pp sp input pins original target s :
  CheckerReturn bias base size ip pp sp input pins original target s ->
  Verdict base ip pp input pins (machine s).
Proof.
  intro Return. split.
  - exact (register_accept _ _ _ _ _ _ _ _ _ _ _ Return).
  - intro Status.
    destruct (checker_reply _ _ _ _ _ _ _ _ _ _ _ Return)
      as [Resource|[[_ (values & last & Run & Word & Memory)]|[Error _]]].
    + rewrite Status in Resource. discriminate.
    + destruct (proj1 (completed _ _ _ _) Run)
        as [[First Values]|(m & n & Hand & Call & Values)]; subst values.
      * left. split; [exact Word|]. exists last. exact (conj First Memory).
      * right. split; [exact Word|]. exists m,n,last. exact (conj Hand (conj Call Memory)).
    + rewrite Status in Error. discriminate.
Qed.

Theorem bytes_pending other value input pins target d :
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
    Verdict heapBase inputBase (pinBase input) input pins (machine final).
Proof.
  intro Space. destruct (bytes_phase_heap other value input pins target d Space) as [bound Run].
  exists bound. intro bits.
  destruct (Run bits) as (steps & final & rest & Limit & Exec & Return & Outcome & Phase & Heap).
  exists steps,final,rest. split; [exact Limit|]. split; [exact Exec|].
  split; [exact Return|]. split; [exact Outcome|]. split; [exact Phase|]. split; [exact Heap|].
  exact (verdict _ _ _ _ _ _ _ _ _ _ _ Return).
Qed.

End AguaLELFPending.
Print Assumptions AguaLELFPending.verdict.
Print Assumptions AguaLELFPending.bytes_pending.
