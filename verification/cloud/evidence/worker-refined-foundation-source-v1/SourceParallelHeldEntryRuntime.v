(** Source-only foundation. Explicitly extend the common runtime with the
    held deferred-count residual entry. This is NOT an old caller stutter
    or Free-only queue entry. The runtime guard checks retained false,
    returned queue local, Held and no transaction; source-PC authorization
    and freshness must additionally be proved by the refined worker.
    No completed call or endpoint equivalence is a transition premise. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceDeferredBase SourceParallelInstallBody
 SourceParallelWorkerClaimMachine SourceParallelCallerMachine
 SourceParallelWorkerStopAvailability SourceParallelWorkerWaitEntryPhases
 SourceSchedulerQueueActorHeldReadPhases SourceSchedulerQueueActorIdleRead
 SourceSchedulerQueueActorState SourceSchedulerRawDeferredState
 SourceSchedulerQueueActorPaths SourceDeferredCallerProgram SourceTypedRefProtocol
 SourcePromiseCallerScheduler SourcePromiseCallerAmbient SourceInstallCallerControl.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelHeldEntryRuntime.
Module W:=SourceParallelWorkerClaimMachine.
Module C:=SourceParallelCallerMachine.
Module S:=SourceParallelWorkerStopAvailability.
Module E:=SourceParallelWorkerWaitEntryPhases.
Module L:=SourceSchedulerQueueActorHeldReadPhases.
Module Q:=SourceSchedulerQueueActorState.
Module I:=SourceSchedulerQueueActorIdleRead.
Module R:=SourceSchedulerRawDeferredState.
Module P:=SourceTypedRefProtocol.
Definition Packet:=SourceParallelInstallBody.Packet.
Definition entered who s:=E.with_queue s(I.enter Packet who(W.scheduler s)).
Definition Ready who s:=
 P.threads(S.reference s)who=P.Returned(inl false) /\
 E.Returned who s /\ L.Held Packet who(W.scheduler s) /\
 R.transaction Packet(Q.shared Packet(W.scheduler s))=None.
Lemma locked_ready who hash base gate ds jobs s:
 E.Locked who hash base gate ds jobs s->
 P.threads(S.reference s)who=P.Returned(inl false)->Ready who s.
Proof. intros[Valid[Returned[Held Transaction]]]FalseReply;repeat split;assumption. Qed.
Lemma selected who s:Q.actors Packet(W.scheduler(entered who s))who=Q.Ready(L.program).
Proof. apply I.selected. Qed.
Lemma other who s observer:observer<>who->
 Q.actors Packet(W.scheduler(entered who s))observer=Q.actors Packet(W.scheduler s)observer.
Proof. intro Different;apply I.other_local;exact Different. Qed.
Lemma shared who s:Q.shared Packet(W.scheduler(entered who s))=Q.shared Packet(W.scheduler s).
Proof. reflexivity. Qed.
Lemma outer who s:
 W.workers(entered who s)=W.workers s /\ W.origins(entered who s)=W.origins s /\
 W.drainRef(entered who s)=W.drainRef s /\ W.mainPC(entered who s)=W.mainPC s.
Proof. repeat split;reflexivity. Qed.
Lemma common_fields who s:
 C.live W.Value(W.common(entered who s))=C.live W.Value(W.common s) /\
 C.stop W.Value(W.common(entered who s))=C.stop W.Value(W.common s) /\
 C.self W.Value(W.common(entered who s))=C.self W.Value(W.common s) /\
 C.counters W.Value(W.common(entered who s))=C.counters W.Value(W.common s).
Proof. repeat split;reflexivity. Qed.
Lemma pending_frame who s:
 SourcePromiseCallerScheduler.project(W.caller(entered who s))=
 SourcePromiseCallerScheduler.project(W.caller s).
Proof. reflexivity. Qed.
Theorem entered_invariant who hash base gate ds jobs s:
 E.Locked who hash base gate ds jobs s->
 L.Invariant Packet who hash base gate ds jobs(L.mkState Packet(W.scheduler(entered who s))L.ReadyRead).
Proof. intro Locked;exact(E.count_entry who hash base gate ds jobs s Locked). Qed.

Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Inductive Step:C.State W.Value->C.State W.Value->Prop:=
 |primitive:forall before after,C.Step W.Value mode fuel pins ds hash parts base gate jobs before after->Step before after
 |held_entry:forall who s,Ready who s->Step(W.common s)(W.common(entered who s)).
Inductive Trace:C.State W.Value->list(C.State W.Value)->C.State W.Value->Prop:=
 |done:forall s,Trace s[s]s
 |more:forall before mid visits after,Step before mid->Trace mid visits after->Trace before(before::visits)after.
Theorem included before visits after:C.Trace W.Value mode fuel pins ds hash parts base gate jobs before visits after->
 Trace before visits after.
Proof. intro Run;induction Run;[constructor|eapply more;[apply primitive;exact H|exact IHRun]]. Qed.
(** This theorem preserves the existing record-pending invariant. It does
    not assert full ordinary queue protocol during the exceptional read. *)
Theorem pending_step before after:Step before after->
 SourceInstallCallerControl.Valid Packet(SourcePromiseCallerScheduler.project(C.caller W.Value before))->
 SourceInstallCallerControl.Valid Packet(SourcePromiseCallerScheduler.project(C.caller W.Value after)).
Proof.
 intro Run;destruct Run as[before after Actual|who s Entry];intro Before.
 - destruct(C.caller_one W.Value mode fuel pins ds hash parts base gate jobs _ _ Actual)as[Same|Caller].
   + rewrite Same;exact Before.
   + eapply SourcePromiseCallerScheduler.valid_step;[exact Caller|exact Before].
 - change(SourceInstallCallerControl.Valid Packet(SourcePromiseCallerScheduler.project(W.caller(entered who s)))).
   rewrite pending_frame;exact Before.
Qed.
Theorem pending_history before visits after:Trace before visits after->
 SourceInstallCallerControl.Valid Packet(SourcePromiseCallerScheduler.project(C.caller W.Value before))->
 SourceInstallCallerControl.Valid Packet(SourcePromiseCallerScheduler.project(C.caller W.Value after)).
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply pending_step;eassumption]. Qed.
End Program.
End SourceParallelHeldEntryRuntime.
Print Assumptions SourceParallelHeldEntryRuntime.entered_invariant.
Print Assumptions SourceParallelHeldEntryRuntime.pending_step.
