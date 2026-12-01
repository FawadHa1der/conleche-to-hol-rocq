(** Every actual resolver tick embeds in the common claimed scheduler.
    The finite drive chooses only the invoking actor's real tick and
    preserves its held record throughout the protocol. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourcePromiseClaimedScheduler SourcePromiseClaimedPhase
 SourcePromiseFineSchedulerExecution SourcePromiseFineGlobalExecution SourcePromiseFinePhase SourceParallelInstallBody
 SourcePromiseProtocol SourcePromiseAtomic SourcePromiseArrayHistory SourceDeferredPromiseLookup ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseClaimedResolverTicks.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Theorem one before result original next event:
 SourcePromiseClaimedPhase.Owns(SourcePromiseFineSchedulerExecution.records before)owner key->SourcePromiseFineSchedulerExecution.workers before owner=SourcePromiseFinePhase.Active key result->
 nth_error(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body before))key=Some original->SourcePromiseProtocol.tick SourceDeferredPromiseLookup.Slot owner original=Some(next,event)->
 exists after,SourcePromiseClaimedScheduler.Step mode fuel pins ds hash parts base gate jobs before after /\
 SourcePromiseFineSchedulerExecution.workers after owner=SourcePromiseFinePhase.Active key result /\ SourcePromiseFineSchedulerExecution.records after=SourcePromiseFineSchedulerExecution.records before /\
 nth_error(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body after))key=Some next.
Proof.
 intros Held Phase At Tick.
 exists(SourcePromiseFineSchedulerExecution.working before owner(ExportRoundsSet.set(SourcePromiseProtocol.State SourceDeferredPromiseLookup.Slot)(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body before))key next)(SourcePromiseFinePhase.Active key result));split.
 - apply SourcePromiseClaimedScheduler.worker;split.
   + rewrite Phase;eapply SourcePromiseFinePhase.tick;[exact At|exact Tick].
   + unfold SourcePromiseClaimedPhase.Allowed;rewrite Phase;exact Held.
 - split.
   + change(SourcePromiseFineGlobalExecution.replace(SourcePromiseFineSchedulerExecution.workers before)owner(SourcePromiseFinePhase.Active key result)owner=SourcePromiseFinePhase.Active key result).
     unfold SourcePromiseFineGlobalExecution.replace;rewrite Nat.eqb_refl;reflexivity.
   + split;[reflexivity|eapply SourcePromiseArrayHistory.same;exact At].
Qed.
Theorem drive steps before result original last:
 SourcePromiseClaimedPhase.Owns(SourcePromiseFineSchedulerExecution.records before)owner key->SourcePromiseFineSchedulerExecution.workers before owner=SourcePromiseFinePhase.Active key result->
 nth_error(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body before))key=Some original->
 SourcePromiseAtomic.drive SourceDeferredPromiseLookup.Slot steps owner original=Some last->
 exists visits after,SourcePromiseClaimedScheduler.Trace mode fuel pins ds hash parts base gate jobs before visits after /\
 SourcePromiseFineSchedulerExecution.workers after owner=SourcePromiseFinePhase.Active key result /\ SourcePromiseFineSchedulerExecution.records after=SourcePromiseFineSchedulerExecution.records before /\
 nth_error(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body after))key=Some last.
Proof.
 revert before original;induction steps as[|steps IH];intros before original Held Phase At Drive;[discriminate|].
 cbn[SourcePromiseAtomic.drive]in Drive.
 destruct(SourcePromiseProtocol.tick SourceDeferredPromiseLookup.Slot owner original)as[[next event]|]eqn:Tick;[|discriminate].
 destruct(one before result original next event Held Phase At Tick)as[mid[Actual[Active[Records Next]]]].
 destruct(SourcePromiseAtomic.done SourceDeferredPromiseLookup.Slot(SourcePromiseProtocol.threads SourceDeferredPromiseLookup.Slot next owner))eqn:Done.
 - injection Drive as Equal;subst last;exists[before;mid],mid;split.
   + eapply SourcePromiseClaimedScheduler.more;[exact Actual|constructor].
   + split;[exact Active|split;[exact Records|exact Next]].
 - assert(Owned:SourcePromiseClaimedPhase.Owns(SourcePromiseFineSchedulerExecution.records mid)owner key)by(rewrite Records;exact Held).
   destruct(IH mid next Owned Active Next Drive)as[visits[after[Trace[After[Same Final]]]]].
   exists(before::visits),after;split;[eapply SourcePromiseClaimedScheduler.more;[exact Actual|exact Trace]|].
   split;[exact After|split;[congruence|exact Final]].
Qed.
Theorem append before visits middle:SourcePromiseClaimedScheduler.Trace mode fuel pins ds hash parts base gate jobs before visits middle->
 forall tail after,SourcePromiseClaimedScheduler.Trace mode fuel pins ds hash parts base gate jobs middle tail after->
 exists joined,SourcePromiseClaimedScheduler.Trace mode fuel pins ds hash parts base gate jobs before joined after.
Proof.
 intro Run;induction Run as[s|s mid visits out First Rest IH];intros tail after Suffix.
 - exists tail;exact Suffix.
 - destruct(IH tail after Suffix)as[joined Trace];exists(s::joined);eapply SourcePromiseClaimedScheduler.more;[exact First|exact Trace].
Qed.
End Program.
End SourcePromiseClaimedResolverTicks.
