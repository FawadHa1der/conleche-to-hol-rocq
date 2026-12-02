(** The literal resolveAll loop visits every slot in array order and
    resolves the empty packet through real resolver calls. Its trace
    updates the promises of the common stopped runtime state in place. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceParallelRuntimeCleanupState SourceParallelRuntimeCleanupTrace
 SourceParallelRuntimeCleanupLift SourcePromiseConcurrentCleanup SourcePromiseResolverProgress
 SourcePromiseProtocol SourcePromiseSlots SourceDeferredPromiseLookup ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelRuntimeCleanupWalk.
Lemma at_append A(front:list A)head rest:
 nth_error(front++head::rest)(length front)=Some head.
Proof. rewrite nth_error_app2 by lia;rewrite Nat.sub_diag;reflexivity. Qed.
Lemma set_append A(front:list A)head rest out:
 ExportRoundsSet.set A(front++head::rest)(length front)out=front++out::rest.
Proof. induction front;cbn[List.app length ExportRoundsSet.set];[reflexivity|rewrite IHfront;reflexivity]. Qed.
Section Result.
Context(T:Type)(owner:nat).
Definition Call s out:=exists values,
 SourcePromiseConcurrentCleanup.Walk SourceDeferredPromiseLookup.Slot SourceDeferredPromiseLookup.empty owner
 (SourceParallelRuntimeCleanupState.slots T s)values /\
 out=SourceParallelRuntimeCleanupState.changed T s values.
Theorem walk before after:
 SourcePromiseConcurrentCleanup.Walk SourceDeferredPromiseLookup.Slot SourceDeferredPromiseLookup.empty owner before after->
 forall front s,SourceParallelRuntimeCleanupTrace.stopped T s->
 SourceParallelRuntimeCleanupState.slots T s=front++before->
 SourceParallelRuntimeCleanupTrace.Trace T s(SourceParallelRuntimeCleanupState.changed T s(front++after)).
Proof.
 intro Calls;induction Calls as[|cell rest out tail Call Calls IH];intros front s Stopped Slots.
 - rewrite<-Slots,SourceParallelRuntimeCleanupState.same;constructor.
 - destruct Call as[start[Invoke[Run Done]]].
   assert(Actual:SourcePromiseProtocol.Runs SourceDeferredPromiseLookup.Slot cell out).
   { eapply SourcePromiseProtocol.call;[exact Invoke|exact Run]. }
   assert(At:nth_error(SourceParallelRuntimeCleanupState.slots T s)(length front)=Some cell).
   { rewrite Slots;apply at_append. }
   pose proof(SourceParallelRuntimeCleanupLift.lift T(length front)cell out Actual s Stopped At)as First.
   rewrite Slots,set_append in First.
   pose proof(IH(front++[out])(SourceParallelRuntimeCleanupState.changed T s(front++out::rest))
    Stopped ltac:(rewrite SourceParallelRuntimeCleanupState.readback,<-app_assoc;reflexivity))as Last.
   rewrite SourceParallelRuntimeCleanupState.overwrite,<-app_assoc in Last;cbn[List.app]in Last.
   eapply SourceParallelRuntimeCleanupTrace.append;[exact First|exact Last].
Qed.
Theorem actual s out:SourceParallelRuntimeCleanupTrace.stopped T s->Call s out->
 SourceParallelRuntimeCleanupTrace.Trace T s out.
Proof.
 intros Stopped[values[Calls Out]];subst out.
 exact(walk _ _ Calls [] s Stopped eq_refl).
Qed.
Theorem complete s:SourceParallelRuntimeCleanupTrace.stopped T s->
 Forall(SourcePromiseProtocol.Good SourceDeferredPromiseLookup.Slot)(SourceParallelRuntimeCleanupState.slots T s)->
 Forall(SourcePromiseResolverProgress.Available SourceDeferredPromiseLookup.Slot owner)(SourceParallelRuntimeCleanupState.slots T s)->
 exists out,Call s out /\ SourceParallelRuntimeCleanupTrace.Trace T s out /\
 Forall(SourcePromiseProtocol.Good SourceDeferredPromiseLookup.Slot)(SourceParallelRuntimeCleanupState.slots T out) /\
 Forall(SourcePromiseResolverProgress.Available SourceDeferredPromiseLookup.Slot owner)(SourceParallelRuntimeCleanupState.slots T out) /\
 Forall(fun cell=>exists value,SourcePromiseSlots.read SourceDeferredPromiseLookup.Slot SourceDeferredPromiseLookup.empty cell=Some value)
 (SourceParallelRuntimeCleanupState.slots T out).
Proof.
 intros Stopped Good Available.
 destruct(SourcePromiseConcurrentCleanup.complete SourceDeferredPromiseLookup.Slot SourceDeferredPromiseLookup.empty owner
  (SourceParallelRuntimeCleanupState.slots T s)Good Available)as[values[Calls[After[Ready[Readable History]]]]].
 exists(SourceParallelRuntimeCleanupState.changed T s values).
 assert(Executed:Call s(SourceParallelRuntimeCleanupState.changed T s values))by(exists values;split;[exact Calls|reflexivity]).
 split;[exact Executed|split;[apply actual;assumption|]].
 exact(conj After(conj Ready Readable)).
Qed.
End Result.
End SourceParallelRuntimeCleanupWalk.
Print Assumptions SourceParallelRuntimeCleanupWalk.actual.
Print Assumptions SourceParallelRuntimeCleanupWalk.complete.
