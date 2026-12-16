(** Use the actual handoff in the tail-call theorem. In particular,
    the row witness, queue reads, phase B calls and physical memory
    cannot be chosen independently for the same acceptance decision. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ELFMapping X64ELFMainCall X64MainTail
  X64ExecutionBound X64CallerExecution X64PLTExecution X64PrintGuard
  AguaLPhysicalMemory AguaLNumericChecker AguaLDriverPhaseHeap
  AguaLELFMainCall AguaLELFChecker AguaLELFWholeImage AguaLELFMainReturn
  AguaLPendingDriver AguaLPendingPhaseB AguaLPendingChecks AguaLPendingOriginDriver
  AguaLPendingFrontend AguaLPendingPrepared AguaLELFTailABI.
Import X64Words X64 X64ELFMapping X64ELFMainCall X64MainTail
  X64ExecutionBound X64CallerExecution X64PLTExecution X64PrintGuard
  AguaLPhysicalMemory AguaLNumericChecker AguaLELFMainCall AguaLELFChecker
  AguaLELFWholeImage AguaLELFMainReturn AguaLPendingDriver
  AguaLPendingPrepared AguaLELFTailABI.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFQueuedRows.

Local Opaque heapBase heapSize stackPointer filePins pltExecute W U.

Definition AcceptedRows input pins final next :=
  regs (machine final) RDX <> W 1 /\
  exists m count last,
    Handoff input pins m count /\
    QueueRows input m count /\
    AguaLPendingOriginDriver.Positions m count /\
    AguaLPendingPhaseB.PendingRun m count last /\
    AguaLPendingChecks.Checks m count last /\
    MemRel (AguaLDriverPhaseHeap.returnLayout heapBase inputBase
      (pinPointer 4194304) input pins) last (dmem next).

Lemma rows_iff input pins final next :
  Z.of_nat (List.length input) <= 64110976827376 ->
  (AcceptedQueue input pins final next <-> AcceptedRows input pins final next).
Proof.
  intro Size. split.
  - intros [Live (m & count & last & Hand & Tail)].
    assert (Small : Z.of_nat (List.length input) < halfModulus) by (unfold halfModulus; lia).
    pose proof (AguaLPendingFrontend.ordered_handoff _ _ _ _ Small Hand) as Rows.
    split; [exact Live|]. exists m,count,last.
    exact (conj Hand (conj (match_rows _ _ _ _ Hand Rows) Tail)).
  - intros [Live (m & count & last & Hand & _ & Tail)].
    split; [exact Live|]. exists m,count,last. exact (conj Hand Tail).
Qed.

Theorem sequential_rows f value input mode rs d target :
  Z.of_nat (List.length input) <= 64110976827376 -> jobs mode < 2 ->
  let first := entry f value input mode rs d target in
  let initial := atChecker f value input mode rs d target in
  exists bound, forall bits, exists steps final rest next,
    (steps <= bound)%nat /\
    drive pltExecute 10 first bits = Some (State initial (startPC 4194304),bits) /\
    drive pltExecute (9+Datatypes.S steps) first bits = Some (final,rest) /\
    drive pltExecute (9+(Datatypes.S steps+10)) first bits =
      Some (State next (printPC 4194304),rest) /\
    CheckerReturn 4194304 heapBase heapSize inputBase (pinPointer 4194304) stackPointer
      input (filePins f) initial (returnPC 4194304) final /\
    PrintEntry input (filePins f) rs target final next /\
    ((regs next RSI = W 0 /\ regs next RDI = acceptWord) <->
      AcceptedRows input (filePins f) final next).
Proof.
  intros Size Few first initial.
  destruct (sequential_tail f value input mode rs d target Size Few) as [bound Run].
  exists bound. intro bits.
  destruct (Run bits) as (steps & final & rest & next & Limit & Start & Body & Tail & Return & ABI).
  exists steps,final,rest,next.
  split; [exact Limit|]. split; [exact Start|]. split; [exact Body|].
  split; [exact Tail|]. split; [exact Return|]. split; [exact ABI|].
  destruct ABI as (_ & _ & _ & _ & _ & _ & _ & _ & Decision).
  exact (iff_trans Decision (rows_iff _ _ _ _ Size)).
Qed.

End AguaLELFQueuedRows.
Print Assumptions AguaLELFQueuedRows.sequential_rows.
