(** Every completed controlled installer returns with its own worker Idle.
    A successful claim keeps the publication index present; the literal
    publication resets the phase, and signal/release preserve that reset. *)
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseRecordCall
 SourcePromiseInstallerControlled SourcePromiseInstallerControlledTail SourcePromiseInstallerControlledHistory
 SourcePromiseCallerChecking SourcePromiseResolverControl SourcePromiseCallerGoodB SourcePromiseClaimAcquired
 SourcePromiseCallerRecordLength SourcePromisePublishPhase SourcePromiseCallerPhaseFrame
 SourcePromiseFineSchedulerExecution SourcePromiseFinePhase SourcePromiseClaimedPhase SourcePromisePublishCall.
Unset Implicit Arguments.
Module SourcePromiseInstallerReturnedIdle.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Theorem returned origin claimed after packet continuation:
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)origin->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state origin(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
 (SourcePromiseRecordCall.state claimed(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))->
 SourcePromiseInstallerControlled.Executed mode fuel pins ds hash parts base gate jobs owner key claimed after packet continuation->
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared after)owner=SourcePromiseFinePhase.Idle.
Proof.
 intros Prefix Claim(computed & resolved & checked & result & good & Packet & Query & Phase & Resolver & Good & Tail).
 destruct(SourcePromiseCallerChecking.executed mode fuel pins ds hash parts base gate jobs owner key origin claimed computed Prefix Claim Query)
 as(Computed & Interleave & Held & Fresh).
 assert(Later:SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs computed checked).
 { eapply SourcePromiseClaimAcquired.append;[exact(SourcePromiseResolverControl.actual mode fuel pins ds hash parts base gate jobs owner key result computed resolved Resolver Held)|exact(SourcePromiseCallerGoodB.actual mode fuel pins ds hash parts base gate jobs owner key result resolved checked Good)]. }
 destruct Held as[cell[At Ticket]].
 destruct(SourcePromiseCallerRecordLength.present mode fuel pins ds hash parts base gate jobs computed checked key cell Later At)as[next Present].
 destruct Tail as(published & signalled & Publish & Signal & Control & Attached).
 assert(Idle:SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared published)owner=SourcePromiseFinePhase.Idle).
 { change(SourcePromisePublishPhase.Holds owner key(SourcePromisePublishCall.state published SourcePromisePublishCall.Done)).
   eapply SourcePromisePublishPhase.history;[exact Publish|exists next;exact Present]. }
 rewrite Attached.
 change(SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared signalled)owner=SourcePromiseFinePhase.Idle).
 pose proof(SourcePromiseCallerPhaseFrame.signal owner key _ _ Signal)as Same.
 change(SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared signalled)=SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared published))in Same.
 rewrite Same;exact Idle.
Qed.
End Program.
End SourcePromiseInstallerReturnedIdle.
Print Assumptions SourcePromiseInstallerReturnedIdle.returned.
