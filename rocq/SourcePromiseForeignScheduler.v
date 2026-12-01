(** While an installer is suspended, other actors execute their actual
    guarded worker steps and record operations. The held record and its
    promise are retained; runtime reference ticks may still interleave. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseClaimedScheduler SourcePromiseClaimedPhase SourcePromiseClaimedFrame
 SourcePromiseFineSchedulerExecution SourcePromiseFineRecordAction SourceParallelInstallBody SourceTypedRefProtocol
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorPacketOrigin SourceTypedRefHistory SourceSchedulerMutex
 SourceInstallForeignAvailable SourceInstallForeignArray SourceInstallHeldArray SourceInstallPublicationArrayValid
 SourceInstallPublicationControl ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseForeignScheduler.
Module S:=SourcePromiseFineSchedulerExecution.
Module C:=SourcePromiseClaimedScheduler.
Module P:=SourcePromiseClaimedPhase.
Module R:=SourcePromiseFineRecordAction.
Module B:=SourceParallelInstallBody.
Definition Foreign observer action:=match action with
 |R.Read owner|R.Claim owner|R.Publish owner _=>observer<>owner|R.Tick _=>True end.
Theorem record_call observer action cell out event:Foreign observer action->R.run action cell=Some(out,event)->
 SourceInstallForeignAvailable.Step B.Packet observer cell event out.
Proof.
 destruct action;cbn[Foreign R.run];intro Different.
 - destruct(R.R.get R.W.Packet owner cell)eqn:Call;[|discriminate].
   intro Result;injection Result as <- <-;eapply SourceInstallForeignAvailable.read;[exact Different|exact Call].
 - destruct(R.R.take R.W.Packet owner cell)eqn:Call;[|discriminate].
   intro Result;injection Result as <- <-;eapply SourceInstallForeignAvailable.claim;[exact Different|exact Call].
 - destruct(R.R.publish R.W.Packet owner packet cell)eqn:Call;[|discriminate].
   intro Result;injection Result as <- <-;eapply SourceInstallForeignAvailable.write;[exact Different|exact Call].
 - intro Call;eapply SourceInstallForeignAvailable.tick;exact Call.
Qed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs observer:nat).
Inductive Step:S.State->S.State->Prop:=
 |worker:forall s owner out phase,observer<>owner->
   P.Step mode fuel pins ds hash parts(S.records s)owner(B.promises(S.body s))(S.workers s owner)out phase->
   Step s(S.working s owner out phase)
 |record:forall s key cell action next event scheduler,Foreign observer action->
   nth_error(S.records s)key=Some cell->R.Allowed(S.workers s)key action->R.run action cell=Some(next,event)->
   SourceSchedulerQueueActorAmbientExecution.Step B.Packet hash base gate ds jobs(B.scheduler(S.body s))scheduler->
   SourceSchedulerQueueActorPacketOrigin.records B.Packet scheduler=
    ExportRoundsSet.set(SourceInstallPublicationControl.State B.Packet)(S.records s)key next->
   Step s(S.recorded s action scheduler)
 |ambient:forall s scheduler,
   SourceSchedulerQueueActorAmbientExecution.Step B.Packet hash base gate ds jobs(B.scheduler(S.body s))scheduler->
   SourceSchedulerQueueActorPacketOrigin.records B.Packet scheduler=S.records s->Step s(S.scheduled s scheduler)
 |wait_cell:forall s out event,SourceTypedRefHistory.Step nat unit(B.waiting(S.body s))event out->Step s(S.waiting s out)
 |commit_mutex:forall s out,SourceSchedulerMutex.Step(B.mutex(S.body s))out->Step s(S.locked s out).
Theorem actual before after:Step before after->C.Step mode fuel pins ds hash parts base gate jobs before after.
Proof. intro Run;destruct Run;[apply C.worker|eapply C.record|apply C.ambient|eapply C.wait_cell|apply C.commit_mutex];eassumption. Qed.
Definition Valid s:=Forall(SourceInstallPublicationControl.Valid B.Packet)(S.records s).
Theorem retained key before after:Step before after->Valid before->P.Owns(S.records before)observer key->
 Valid after /\ P.Owns(S.records after)observer key /\
 nth_error(B.promises(S.body after))key=nth_error(B.promises(S.body before))key.
Proof.
 intro Run;pose proof(actual _ _ Run)as Shared;intros Good Held.
 split;[eapply C.valid_step;[exact Shared|exact Good]|].
 destruct Run as[s owner out phase Different Worker|s index cell action next event scheduler ForeignCall At Allowed Call Physical Records|
 s scheduler Physical Records|s out event Physical|s out Physical].
 - split;[exact Held|eapply SourcePromiseClaimedFrame.preserved;[exact Different|exact Held|exact Worker]].
 - split;[|reflexivity].
   change(P.Owns(SourceSchedulerQueueActorPacketOrigin.records B.Packet scheduler)observer key);rewrite Records.
   eapply SourceInstallHeldArray.one;[|exact Good|exact Held].
   eapply SourceInstallForeignArray.indexed;[exact At|eapply record_call;[exact ForeignCall|exact Call]].
 - split;[change(P.Owns(SourceSchedulerQueueActorPacketOrigin.records B.Packet scheduler)observer key);rewrite Records;exact Held|reflexivity].
 - split;[exact Held|reflexivity].
 - split;[exact Held|reflexivity].
Qed.
Inductive Runs:S.State->S.State->Prop:=done:forall s,Runs s s|more:forall s mid out,Step s mid->Runs mid out->Runs s out.
Theorem history key before after:Runs before after->Valid before->P.Owns(S.records before)observer key->
 Valid after /\ P.Owns(S.records after)observer key /\
 nth_error(B.promises(S.body after))key=nth_error(B.promises(S.body before))key.
Proof.
 intro Run;induction Run as[s|s mid out First Rest IH];intros Good Held.
 - split;[exact Good|split;[exact Held|reflexivity]].
 - destruct(retained key s mid First Good Held)as[Mid[Owned Same]].
   destruct(IH Mid Owned)as[Last[Final Equal]];split;[exact Last|split;[exact Final|congruence]].
Qed.
End Program.
End SourcePromiseForeignScheduler.
