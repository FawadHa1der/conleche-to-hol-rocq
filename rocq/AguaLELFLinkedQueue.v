(** Strengthen the existing verdict for any return of the compiled
    checker. The ABI resource guard gives the input bound automatically
    on a non-declined return. The memory witness is for the same final
    heap as the actual phase B run. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64NumericExecution AguaL AguaLPhysicalMemory
  AguaLCheckerGuarded AguaLLoadedDriver AguaLNumericChecker AguaLDriverPhaseHeap
  AguaLELFPending AguaCheckerDriverAcceptance AguaLPendingPhaseB AguaLPendingDriver
  AguaLPendingChecks AguaLPendingDecode AguaLPendingReads AguaLPendingLoaded
  AguaLPendingDecodedCalls AguaLPendingPrepared AguaLPendingLinked AguaLPendingFrontend
  AguaLPendingSyntax AguaLPendingRichQueue AguaLPendingValueCalls
  AguaLFrontAllFileFast AguaLPreparedSourceRows.
Import ListNotations X64Words X64 X64NumericExecution AguaLPhysicalMemory
  AguaLNumericChecker AguaLDriverPhaseHeap AguaLELFPending AguaLPendingPhaseB
  AguaLPendingDriver AguaLPendingChecks AguaLPendingDecode AguaLPendingReads
  AguaLPendingLoaded AguaLPendingDecodedCalls AguaLPendingPrepared AguaLPendingLinked.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFLinkedQueue.

Local Opaque U W checkerAccept queueOf decPend.

Definition SourceQueue input m count queue :=
  AguaLPendingSyntax.QueueSyntax input m count queue /\
  (exists user, AguaLFrontAllFileFast.Parsed input user /\
     exists! items, AguaLPendingRichQueue.aligned
         (AguaLPreparedSourceRows.preparedDecls user) queue items) /\
  (forall j, (j < List.length queue)%nat ->
    AguaLPendingValueCalls.Recorded m j (nth j queue defaultPending)).

Definition Connected input pins m count last :=
  Handoff input pins m count /\ PendingRun m count last /\ Checks m count last /\
  QueueRows input m count /\
  Linked input m count (queueOf m (Z.to_nat (U count))) /\
  SourceQueue input m count (queueOf m (Z.to_nat (U count))) /\
  records last = records m /\ erecP last = erecP m /\
  (exists! queue, PendR m queue /\
    forall j, (j < List.length queue)%nat ->
      DecodedCall m j (nth j queue defaultPending)).

Theorem connect input pins m count last :
  Z.of_nat (List.length input) < halfModulus ->
  Handoff input pins m count -> PendingRun m count last ->
  Connected input pins m count last.
Proof.
  intros Small Hand Run.
  destruct (AguaLPendingLinked.handoff _ _ _ _
    (AguaLPendingFrontend.ordered_handoff _ _ _ _ Small Hand) Hand)
    as (Rows & Link & Related & Unique).
  destruct (decoded_calls _ _ _ _ Related (proj1 (proj2 (proj2 Hand))) Run)
    as [Same [Pool Calls]].
  split; [exact Hand|]. split; [exact Run|]. split; [exact (checks _ _ _ Run)|].
  split; [exact Rows|]. split; [exact Link|].
  pose proof (AguaLPendingSyntax.syntax _ _ _ _ Link) as Syntax.
  split.
  { split; [exact Syntax|]. split.
    - exact (AguaLPendingRichQueue.translate _ _ _ _ Syntax).
    - intros j Inside. exact (AguaLPendingValueCalls.recorded _ _ _ (Calls j Inside)). }
  split; [exact Same|]. split; [exact Pool|].
  exists (queueOf m (Z.to_nat (U count))). split; [exact (conj Related Calls)|].
  intros other [R _]. exact (unique_queue _ _ _ Related R).
Qed.

Theorem accepted bias base size ip pp sp input pins original target s :
  CheckerReturn bias base size ip pp sp input pins original target s ->
  ((regs (machine s) RDX = W 0 /\ regs (machine s) RAX = checkerAccept) <->
   (regs (machine s) RDX <> W 1 /\
    exists m count last, Connected input pins m count last /\
      MemRel (returnLayout base ip pp input pins) last (dmem (machine s)))).
Proof.
  intro Return.
  pose proof (register_accept _ _ _ _ _ _ _ _ _ _ _ Return) as Registers.
  split.
  - intros [Status Value].
    pose proof (proj1 (proj1 Registers (conj Status Value))) as Live.
    pose proof (proj2 (proj2 (proj2 (proj1 Return))) Live) as Fits.
    destruct (machine_checks _ _ _ _ _ _ (verdict _ _ _ _ _ _ _ _ _ _ _ Return)
      Status Value) as (m & count & last & Hand & Run & Trace & Memory).
    split; [exact Live|]. exists m,count,last.
    exact (conj (connect _ _ _ _ _ (proj1 (proj2 Fits)) Hand Run) Memory).
  - intros [Live (m & count & last & [Hand [Run _]] & _)].
    apply (proj2 Registers). split; [exact Live|]. exists m,count,last. exact (conj Hand Run).
Qed.

End AguaLELFLinkedQueue.
Print Assumptions AguaLELFLinkedQueue.connect.
Print Assumptions AguaLELFLinkedQueue.accepted.
