(** Primitive resolver instructions after the stop flag was set. This
    phase has the same runtime state and exact indexed promise effects.
    It does not reuse pre-cleanup packet-origin or fresh-claim invariants. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceParallelCallerMachine SourceParallelRuntimeCleanupState
 SourceDeferredPromiseLookup SourcePromiseProtocol SourcePromiseArrayHistory SourceTypedRefProtocol ExportRoundsSet.
Unset Implicit Arguments.
Module SourceParallelRuntimeCleanupTrace.
Section Result.
Context(T:Type).
Definition stopped(s:SourceParallelCallerMachine.State T):=
 SourceTypedRefProtocol.cell(SourceParallelCallerMachine.stop T s)=Some true.
Inductive Step:SourceParallelCallerMachine.State T->SourceParallelCallerMachine.State T->Prop:=
 |invoke:forall s key cell owner value next,stopped s->
  nth_error(SourceParallelRuntimeCleanupState.slots T s)key=Some cell->
  SourcePromiseProtocol.invoke SourceDeferredPromiseLookup.Slot owner value cell=Some next->
  Step s(SourceParallelRuntimeCleanupState.changed T s
   (ExportRoundsSet.set(SourcePromiseProtocol.State SourceDeferredPromiseLookup.Slot)
    (SourceParallelRuntimeCleanupState.slots T s)key next))
 |tick:forall s key cell owner next event,stopped s->
  nth_error(SourceParallelRuntimeCleanupState.slots T s)key=Some cell->
  SourcePromiseProtocol.tick SourceDeferredPromiseLookup.Slot owner cell=Some(next,event)->
  Step s(SourceParallelRuntimeCleanupState.changed T s
   (ExportRoundsSet.set(SourcePromiseProtocol.State SourceDeferredPromiseLookup.Slot)
    (SourceParallelRuntimeCleanupState.slots T s)key next)).
Inductive Trace:SourceParallelCallerMachine.State T->SourceParallelCallerMachine.State T->Prop:=
 |done:forall s,Trace s s
 |more:forall s mid out,Step s mid->Trace mid out->Trace s out.
Theorem append s mid out:Trace s mid->Trace mid out->Trace s out.
Proof. intro Run;induction Run;intro Tail;[exact Tail|eapply more;[exact H|apply IHRun;exact Tail]]. Qed.
Theorem projected s out:Trace s out->SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot
 (SourceParallelRuntimeCleanupState.slots T s)(SourceParallelRuntimeCleanupState.slots T out).
Proof.
 intro Run;induction Run;[constructor|eapply SourcePromiseArrayHistory.more;[|exact IHRun]].
 destruct H.
 - eapply SourcePromiseArrayHistory.indexed;[exact H0|eapply SourcePromiseProtocol.call;[exact H1|constructor]].
 - eapply SourcePromiseArrayHistory.indexed;[exact H0|eapply SourcePromiseProtocol.step;[exact H1|constructor]].
Qed.
Theorem frame s out:Trace s out->
 out=SourceParallelRuntimeCleanupState.changed T s(SourceParallelRuntimeCleanupState.slots T out).
Proof.
 intro Run;induction Run.
 - symmetry;apply SourceParallelRuntimeCleanupState.same.
 - rewrite IHRun;destruct H;apply SourceParallelRuntimeCleanupState.overwrite.
Qed.
Theorem remains_stopped s out:Trace s out->stopped s->stopped out.
Proof. intros Run Before;rewrite(frame s out Run);exact Before. Qed.
End Result.
End SourceParallelRuntimeCleanupTrace.
Print Assumptions SourceParallelRuntimeCleanupTrace.projected.
Print Assumptions SourceParallelRuntimeCleanupTrace.frame.
