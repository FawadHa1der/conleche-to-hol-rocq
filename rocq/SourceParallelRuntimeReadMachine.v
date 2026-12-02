(** Extend the common execution with the standalone locked count read.
    This call has an explicit source-program entry and selected reference
    instructions. It is not asserted to be a trace of the older queue
    grammar, which admits ReadCount only in its free-mutex mode.
    Existing primitive traces embed here; the new call preserves physical
    validity and pending record ownership by checked operational proofs. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelRuntimeMachine SourceParallelCallerMachine
 SourcePromiseCallerLockedRead SourcePromiseCallerScheduler SourcePromiseCallerPhysical
 SourceParallelInstallBody SourceInstallCallerControl SourceSchedulerQueueActorState
 SourceSchedulerQueueActorMutexProtocol SourceSchedulerMutex.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelRuntimeReadMachine.
Section Result.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Read owner before after value:=exists caller,
 SourcePromiseCallerLockedRead.Call ds hash base gate jobs owner(SourceParallelCallerMachine.caller T before)caller value /\
 after=SourceParallelCallerMachine.scheduled T before caller.
Definition Held owner s:=SourceSchedulerQueueActorMutexProtocol.phase SourceParallelInstallBody.Packet owner
 (SourceSchedulerQueueActorState.shared SourceParallelInstallBody.Packet
 (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T s)))=SourceSchedulerMutex.Held.
Inductive Step:SourceParallelCallerMachine.State T->SourceParallelCallerMachine.State T->Prop:=
 |primitive:forall before after,
   SourceParallelRuntimeMachine.Step T mode fuel pins ds hash parts base gate jobs before after->Step before after
 |locked_read:forall owner before after value,Held owner before->Read owner before after value->Step before after.
Inductive Trace:SourceParallelCallerMachine.State T->list(SourceParallelCallerMachine.State T)->SourceParallelCallerMachine.State T->Prop:=
 |done:forall s,Trace s[s]s
 |more:forall s middle visits out,Step s middle->Trace middle visits out->Trace s(s::visits)out.
Theorem included before visits after:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after->Trace before visits after.
Proof. intro Run;induction Run;[constructor|eapply more;[apply primitive;exact H|exact IHRun]]. Qed.
Definition Valid s:=
 SourcePromiseCallerPhysical.Valid ds hash base gate jobs(SourceParallelCallerMachine.caller T s) /\
 SourceInstallCallerControl.Valid SourceParallelInstallBody.Packet
 (SourcePromiseCallerScheduler.project(SourceParallelCallerMachine.caller T s)).
Theorem one before after:Step before after->Valid before->Valid after.
Proof.
 intro Run;destruct Run as[before after Actual|owner before after value HeldBefore ReadCall];intro Before.
 - destruct(SourceParallelRuntimeMachine.caller_one T mode fuel pins ds hash parts base gate jobs _ _ Actual)as[Same|Caller].
   + unfold Valid;rewrite Same;exact Before.
   + destruct Before as[Physical Pending];split.
     * exact(SourcePromiseCallerPhysical.step mode fuel pins ds hash parts base gate jobs _ _ Caller Physical).
     * exact(SourcePromiseCallerScheduler.valid_step mode fuel pins ds hash parts base gate jobs _ _ Caller Pending).
 - destruct ReadCall as[caller[Call After]];subst after;destruct Before as[Physical Pending];split.
   + exact(SourcePromiseCallerLockedRead.physical ds hash base gate jobs owner _ _ value Call Physical).
   + exact(SourcePromiseCallerLockedRead.pending_valid ds hash base gate jobs owner _ _ value Call Pending).
Qed.
Theorem history before visits after:Trace before visits after->Valid before->Valid after.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply one;eassumption]. Qed.
Theorem initialized stride programs visits after:
 Trace(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)visits after->Valid after.
Proof.
 intro Run;eapply history;[exact Run|split].
 - apply(SourcePromiseCallerPhysical.initialized mode fuel pins ds hash parts base gate jobs);constructor.
 - exact(SourcePromiseCallerScheduler.initialized ds hash base gate jobs).
Qed.
Theorem read_frame owner before after value:Read owner before after value->
 SourceParallelCallerMachine.live T after=SourceParallelCallerMachine.live T before /\
 SourceParallelCallerMachine.stop T after=SourceParallelCallerMachine.stop T before /\
 SourceParallelCallerMachine.self T after=SourceParallelCallerMachine.self T before /\
 SourceParallelCallerMachine.counters T after=SourceParallelCallerMachine.counters T before.
Proof. intros[caller[Call After]];subst after;repeat split;reflexivity. Qed.
End Result.
End SourceParallelRuntimeReadMachine.
Print Assumptions SourceParallelRuntimeReadMachine.initialized.
Print Assumptions SourceParallelRuntimeReadMachine.included.
