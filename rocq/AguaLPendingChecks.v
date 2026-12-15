(** The address checks and individual calls below are extracted from a
    single witnessed phase B execution, including the empty queue. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 AguaL AguaLAbiLayout AguaLPhysicalMemory
  AguaLArenaHandleBitOps AguaCheckerSourceProgram AguaCheckerDriverAcceptance
  AguaLPendingRange AguaLPendingItem AguaLPendingReads AguaLPendingPhaseB AguaLPendingDriver
  AguaLDriverPhaseHeap AguaLELFPending.
Import ListNotations X64Words X64 AguaLAbiLayout AguaLPhysicalMemory
  AguaLArenaHandleBitOps AguaLPendingPhaseB AguaLPendingDriver AguaLDriverPhaseHeap
  AguaLELFPending.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingChecks.

Local Opaque AguaCheckerSourceProgram abiFuelM AguaL.exec AguaL.invoke checkerAccept U W.

Definition Checked tag limit last i :=
  Z.of_nat i < 4611686018427387904 /\
  U (mul (W 3) (W (Z.of_nat i))) = 3 * Z.of_nat i /\
  U (add (mul (W 3) (W (Z.of_nat i))) (W 2)) = 3 * Z.of_nat i + 2 /\
  exists fuel start middle,
    AguaL.invoke AguaCheckerSourceProgram (AguaL.exec AguaCheckerSourceProgram fuel)
      "check_pending" [W (Z.of_nat i);tag] start = AguaL.Ok ([W 0],middle) /\
    AguaLPendingItem.Item (W (Z.of_nat i)) tag (AguaL.heap start) (AguaL.heap middle) /\
    AguaLPendingRange.Ordered tag (Datatypes.S i) limit (AguaL.heap middle) last.

Definition Checks m count last :=
  AguaLPendingReads.records last = AguaLPendingReads.records m /\
  (forall i, (i < Z.to_nat (U count))%nat -> AguaLPendingReads.ReadAt m i) /\
  exists tag, AguaL.ld64 m (AguaL.tier0 240) (W 3) = AguaL.Ok tag /\
    AguaLPendingRange.Ordered tag 0 (Z.to_nat (U count))
      (AguaL.heap (pendingState m count)) last /\
    (forall i, (i < Z.to_nat (U count))%nat -> Checked tag (Z.to_nat (U count)) last i).

Theorem checks m count last : PendingRun m count last -> Checks m count last.
Proof.
  intro Pending. destruct (AguaLPendingReads.pending_reads _ _ _ Pending) as [Same [_ Each]].
  split; [exact Same|]. split; [exact Each|].
  destruct Pending as (k & tag & returned & final & _ & Header & Run & Last). subst last.
  destruct (AguaLPendingRange.complete _ _ _ _ _ _ Run) as [_ Order].
  exists tag. split; [exact Header|]. split; [exact Order|].
  intros i Inside.
  destruct (AguaLPendingRange.at_index _ _ _ _ _ i Order ltac:(lia))
    as [Small (fuel & start & values & middle & Call & Tail)].
  destruct (AguaLPendingItem.item _ _ _ _ _ _ Call) as [Values Trace]. subst values.
  assert (Index : U (W (Z.of_nat i)) = Z.of_nat i)
    by (apply word_constant_value; unfold wordModulus; lia).
  destruct (AguaLPendingItem.addresses (W (Z.of_nat i)) ltac:(lia)) as [Base Upper].
  rewrite Index in Base, Upper.
  split; [exact Small|]. split; [exact Base|]. split; [exact Upper|].
  exists fuel,start,middle. exact (conj Call (conj Trace Tail)).
Qed.

(** Keep the memory at return for the actual final heap of check_pending_go. *)
Theorem machine_checks base ip pp input pins d :
  Verdict base ip pp input pins d ->
  regs d RDX = W 0 -> regs d RAX = checkerAccept ->
  exists m count last, Handoff input pins m count /\ PendingRun m count last /\
    Checks m count last /\ MemRel (returnLayout base ip pp input pins) last (dmem d).
Proof.
  intros [_ Success] Status Accept.
  destruct (Success Status) as [[Reject _]|[_ (m & n & last & Hand & Run & Memory)]].
  - exfalso. apply reject_distinct. exact (eq_trans (eq_sym Reject) Accept).
  - exists m,n,last. exact (conj Hand (conj Run (conj (checks _ _ _ Run) Memory))).
Qed.
End AguaLPendingChecks.
Print Assumptions AguaLPendingChecks.checks.
Print Assumptions AguaLPendingChecks.machine_checks.
