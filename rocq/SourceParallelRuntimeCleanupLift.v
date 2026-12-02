(** Every resolver invocation and tick is attached to the same indexed
    promise in the common runtime state. The finite resolver execution
    may advance an existing mutex holder before the cleanup caller. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceParallelRuntimeCleanupState SourceParallelRuntimeCleanupTrace
 SourceDeferredPromiseLookup SourcePromiseProtocol SourcePromiseArrayHistory ExportRoundsSet.
Unset Implicit Arguments.
Module SourceParallelRuntimeCleanupLift.
Lemma set_same A(states:list A)key value:nth_error states key=Some value->
 ExportRoundsSet.set A states key value=states.
Proof.
 revert key;induction states as[|head rest IH];intros[|key]At;cbn[nth_error]in At;try discriminate.
 - injection At as Equal;subst head;reflexivity.
 - cbn[ExportRoundsSet.set];rewrite(IH key At);reflexivity.
Qed.
Lemma set_twice A(states:list A)key first last:
 ExportRoundsSet.set A(ExportRoundsSet.set A states key first)key last=
 ExportRoundsSet.set A states key last.
Proof. revert key;induction states;intros[|key];cbn[ExportRoundsSet.set];try reflexivity;rewrite IHstates;reflexivity. Qed.
Section Result.
Context(T:Type).
Theorem lift key before after:SourcePromiseProtocol.Runs SourceDeferredPromiseLookup.Slot before after->
 forall s,SourceParallelRuntimeCleanupTrace.stopped T s->
 nth_error(SourceParallelRuntimeCleanupState.slots T s)key=Some before->
 SourceParallelRuntimeCleanupTrace.Trace T s(SourceParallelRuntimeCleanupState.changed T s
 (ExportRoundsSet.set(SourcePromiseProtocol.State SourceDeferredPromiseLookup.Slot)
  (SourceParallelRuntimeCleanupState.slots T s)key after)).
Proof.
 intro Run;induction Run as[before|before owner value mid after Invoke Run IH|before owner event mid after Tick Run IH];intros s Stopped At.
 - assert(Reset:ExportRoundsSet.set(SourcePromiseProtocol.State SourceDeferredPromiseLookup.Slot)
    (SourceParallelRuntimeCleanupState.slots T s)key before=SourceParallelRuntimeCleanupState.slots T s)
    by(exact(set_same _ _ _ _ At)).
   rewrite Reset,SourceParallelRuntimeCleanupState.same;constructor.
 - pose proof(IH(SourceParallelRuntimeCleanupState.changed T s
    (ExportRoundsSet.set _ (SourceParallelRuntimeCleanupState.slots T s)key mid))
    Stopped(SourcePromiseArrayHistory.same _ _ _ _ _ At))as Tail.
   rewrite SourceParallelRuntimeCleanupState.readback,SourceParallelRuntimeCleanupState.overwrite,set_twice in Tail.
   eapply SourceParallelRuntimeCleanupTrace.more;[eapply SourceParallelRuntimeCleanupTrace.invoke;[exact Stopped|exact At|exact Invoke]|exact Tail].
 - pose proof(IH(SourceParallelRuntimeCleanupState.changed T s
    (ExportRoundsSet.set _ (SourceParallelRuntimeCleanupState.slots T s)key mid))
    Stopped(SourcePromiseArrayHistory.same _ _ _ _ _ At))as Tail.
   rewrite SourceParallelRuntimeCleanupState.readback,SourceParallelRuntimeCleanupState.overwrite,set_twice in Tail.
   eapply SourceParallelRuntimeCleanupTrace.more;[eapply SourceParallelRuntimeCleanupTrace.tick;[exact Stopped|exact At|exact Tick]|exact Tail].
Qed.
End Result.
End SourceParallelRuntimeCleanupLift.
Print Assumptions SourceParallelRuntimeCleanupLift.lift.
