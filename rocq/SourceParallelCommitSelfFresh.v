(** The complete timed commit self-install preserves the initialized
    promise/claim invariant. The body is recovered from the exact timed
    trace, then its actual returned head is followed through deferRecord. *)
From ConLeche Require Import Syntax SourceParallelInstallBody SourceParallelInstallTimingBody
 SourceParallelCommitSelfTimed SourceParallelBodyExecution SourceParallelPromiseInvariant
 SourceParallelCommitDeferFresh SourceSchedulerQueueActorAmbientExecution.
Unset Implicit Arguments.
Module SourceParallelCommitSelfFresh.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem preserved key s liveBefore selfBefore countersBefore t0 ts te t1 out liveAfter selfAfter countersAfter:
 SourceParallelCommitSelfTimed.Run mode fuel pins ds hash parts base gate jobs key s liveBefore selfBefore countersBefore t0 ts te t1 out liveAfter selfAfter countersAfter->
 SourceParallelInstallBody.Resources ds hash base gate jobs(SourceParallelCommitSelfTimed.caller liveBefore)s->
 SourceParallelPromiseInvariant.Holds s->SourceParallelPromiseInvariant.Holds out.
Proof.
 intros(timing & afterGet & getEvents & installed & continuation & setEvents & old & counterEvents & counterValues & Clock0 & Get & Timed & Stored & Deferred & Clock1 & Counters)Resources Before.
 pose proof(SourceParallelInstallTimingBody.executed _ _ _ _ _ _ _ _ _ _ _ _ _ _ Timed)as Body.
 destruct(SourceParallelBodyExecution.actual mode fuel pins ds hash parts base gate jobs _ _ _ _ _ _ Body)as(Actual & Actor).
 eapply SourceParallelCommitDeferFresh.preserved;[exact Deferred| |exact Actor|].
 - eapply SourceSchedulerQueueActorAmbientExecution.history;[exact Actual|exact(proj1 Resources)].
 - eapply SourceParallelPromiseInvariant.body;[exact Body|exact Resources|exact Before].
Qed.
End Program.
End SourceParallelCommitSelfFresh.
Print Assumptions SourceParallelCommitSelfFresh.preserved.
