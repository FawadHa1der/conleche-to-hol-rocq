(** Source-only reply-shape invariant used to project selected record PCs.
    Shape follows from the actual invocation and physical reference ticks;
    no expected answer, completed call, or semantic history is assumed.
    This does not prove termination or native reference identity. *)
From Stdlib Require Import Lists.List.
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import Syntax.
From ConLeche Require Import SourceDeferredBase.
From ConLeche Require Import SourcePromiseRecordCall.
From ConLeche Require Import SourcePromiseFineRecordAction.
From ConLeche Require Import SourcePromiseRecordInvocation.
From ConLeche Require Import SourcePromiseCallerScheduler.
From ConLeche Require Import SourcePromiseCallerForeign.
From ConLeche Require Import SourcePromiseFineSchedulerExecution.
From ConLeche Require Import SourceParallelInstallBody.
From ConLeche Require Import SourceInstallPublicationControl.
From ConLeche Require Import SourceInstallPublicationArray.
From ConLeche Require Import SourceInstallRecordState.
From ConLeche Require Import SourceTypedRefProtocol.
From ConLeche Require Import SourceTypedRefHistory.
From ConLeche Require Import SourceTypedRefThreadFrames.
From ConLeche Require Import SourceSchedulerQueueActorPacketOrigin.
From ConLeche Require Import ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseRecordReplyShape.
Definition Kind command (phase:SourceTypedRefProtocol.Phase
 (SourceInstallRecordState.RecordState SourceParallelInstallBody.Packet) bool):Prop:=
 match command,phase with
 |SourcePromiseRecordCall.Peek,SourceTypedRefProtocol.WaitingGet
 |SourcePromiseRecordCall.Peek,SourceTypedRefProtocol.HeldGet _ _
 |SourcePromiseRecordCall.Peek,SourceTypedRefProtocol.Returned(inl _)
 |SourcePromiseRecordCall.Take,SourceTypedRefProtocol.WaitingModify _
 |SourcePromiseRecordCall.Take,SourceTypedRefProtocol.HeldModify _ _
 |SourcePromiseRecordCall.Take,SourceTypedRefProtocol.Returned(inr _)=>True
 |_,_=>False end.
Definition At command owner key (records:list(SourceInstallPublicationControl.State SourceParallelInstallBody.Packet)):=
 exists cell,nth_error records key=Some cell /\
 Kind command(SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)owner).
Lemma tick_kind command raw owner actor out event:
 SourceTypedRefProtocol.tick actor raw=Some(out,event)->
 Kind command(SourceTypedRefProtocol.threads raw owner)->
 Kind command(SourceTypedRefProtocol.threads out owner).
Proof.
 intros Run Before;destruct(Nat.eq_dec owner actor)as[Equal|Different].
 - subst actor;destruct command;
   destruct(SourceTypedRefProtocol.threads raw owner)as[| |f|value copied|f value|reply|value]eqn:Phase;
   cbn[Kind]in Before;try contradiction;
   unfold SourceTypedRefProtocol.tick in Run;rewrite Phase in Run;try discriminate.
   + destruct(SourceTypedRefProtocol.cell raw);injection Run as Equal Event;subst out event;
     [cbn[SourceTypedRefProtocol.threads];rewrite SourceTypedRefProtocol.same;exact I|rewrite Phase;exact I].
   + destruct copied;injection Run as Equal Event;subst out event;
     cbn[SourceTypedRefProtocol.update SourceTypedRefProtocol.threads];rewrite SourceTypedRefProtocol.same;exact I.
   + destruct(SourceTypedRefProtocol.cell raw);injection Run as Equal Event;subst out event;
     [cbn[SourceTypedRefProtocol.threads];rewrite SourceTypedRefProtocol.same;exact I|rewrite Phase;exact I].
   + injection Run as Equal Event;subst out event;
     cbn[SourceTypedRefProtocol.threads];rewrite SourceTypedRefProtocol.same;exact I.
 - rewrite(SourceTypedRefThreadFrames.tick_other
    (SourceInstallRecordState.RecordState SourceParallelInstallBody.Packet)bool raw actor out event Run owner Different).
   exact Before.
Qed.
Lemma advance_kind command cell owner actor out event:
 SourceInstallPublicationControl.advance SourceParallelInstallBody.Packet actor cell=Some(out,event)->
 Kind command(SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)owner)->
 Kind command(SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet out)owner).
Proof.
 unfold SourceInstallPublicationControl.advance;
 destruct(SourceTypedRefProtocol.tick actor(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell))as[[raw effect]|]eqn:Run;[|discriminate].
 intros Equal Before;injection Equal as Out Event;subst out event.
 assert(Next:Kind command(SourceTypedRefProtocol.threads raw owner))by(eapply tick_kind;[exact Run|exact Before]).
 destruct effect as[|who value|who old answer value|who old value];
 cbn[SourceInstallPublicationControl.observed SourceInstallPublicationControl.kept SourceInstallPublicationControl.reference];try exact Next.
 destruct answer;exact Next.
Qed.
Lemma invoked_kind command owner cell next event:
 SourcePromiseFineRecordAction.run(SourcePromiseRecordCall.action command owner)cell=Some(next,event)->
 Kind command(SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet next)owner).
Proof.
 destruct command;intro Call.
 - change(option_map(fun out=>(out,SourceTypedRefProtocol.Silent))
    (option_map(SourceInstallPublicationControl.kept SourceParallelInstallBody.Packet cell)
     (SourceTypedRefHistory.invoke _ bool owner SourceTypedRefHistory.Get
      (SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)))=Some(next,event))in Call.
   destruct(SourceTypedRefHistory.invoke _ bool owner SourceTypedRefHistory.Get
    (SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell))as[raw|]eqn:Run;
    cbn[option_map]in Call;[|discriminate].
   injection Call as Next Event;subst next event.
   change(Kind SourcePromiseRecordCall.Peek(SourceTypedRefProtocol.threads raw owner)).
   rewrite(SourceTypedRefThreadFrames.invoke_owner _ bool _ owner _ raw Run);exact I.
 - change(option_map(fun out=>(out,SourceTypedRefProtocol.Silent))
    (option_map(SourceInstallPublicationControl.kept SourceParallelInstallBody.Packet cell)
     (SourceTypedRefHistory.invoke _ bool owner(SourceTypedRefHistory.ModifyGet(SourceInstallRecordState.take SourceParallelInstallBody.Packet))
      (SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)))=Some(next,event))in Call.
   destruct(SourceTypedRefHistory.invoke _ bool owner(SourceTypedRefHistory.ModifyGet(SourceInstallRecordState.take SourceParallelInstallBody.Packet))
    (SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell))as[raw|]eqn:Run;
    cbn[option_map]in Call;[|discriminate].
   injection Call as Next Event;subst next event.
   change(Kind SourcePromiseRecordCall.Take(SourceTypedRefProtocol.threads raw owner)).
   rewrite(SourceTypedRefThreadFrames.invoke_owner _ bool _ owner _ raw Run);exact I.
Qed.
Lemma foreign_action command observer actor action cell next event:
 observer<>actor->SourcePromiseRecordInvocation.callers action=[actor]->
 SourcePromiseFineRecordAction.run action cell=Some(next,event)->
 Kind command(SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)observer)->
 Kind command(SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet next)observer).
Proof.
 intros Different Calls Run Before;destruct action as[who|who|who packet|who];
 cbn[SourcePromiseRecordInvocation.callers]in Calls;try discriminate;
 injection Calls as Equal;subst who.
 - change(option_map(fun out=>(out,SourceTypedRefProtocol.Silent))
    (option_map(SourceInstallPublicationControl.kept SourceParallelInstallBody.Packet cell)
     (SourceTypedRefHistory.invoke _ bool actor SourceTypedRefHistory.Get
      (SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)))=Some(next,event))in Run.
   destruct(SourceTypedRefHistory.invoke _ bool actor SourceTypedRefHistory.Get
    (SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell))as[raw|]eqn:Invoke;
    cbn[option_map]in Run;[|discriminate].
   injection Run as Next Event;subst next event.
   change(Kind command(SourceTypedRefProtocol.threads raw observer)).
   rewrite(SourceTypedRefThreadFrames.invoke_other _ bool _ actor _ raw Invoke observer Different);exact Before.
 - change(option_map(fun out=>(out,SourceTypedRefProtocol.Silent))
    (option_map(SourceInstallPublicationControl.kept SourceParallelInstallBody.Packet cell)
     (SourceTypedRefHistory.invoke _ bool actor(SourceTypedRefHistory.ModifyGet(SourceInstallRecordState.take SourceParallelInstallBody.Packet))
      (SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)))=Some(next,event))in Run.
   destruct(SourceTypedRefHistory.invoke _ bool actor(SourceTypedRefHistory.ModifyGet(SourceInstallRecordState.take SourceParallelInstallBody.Packet))
    (SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell))as[raw|]eqn:Invoke;
    cbn[option_map]in Run;[|discriminate].
   injection Run as Next Event;subst next event.
   change(Kind command(SourceTypedRefProtocol.threads raw observer)).
   rewrite(SourceTypedRefThreadFrames.invoke_other _ bool _ actor _ raw Invoke observer Different);exact Before.
 - change(option_map(fun out=>(out,SourceTypedRefProtocol.Silent))
    (match SourceInstallPublicationControl.ticket SourceParallelInstallBody.Packet cell with
     |SourceInstallPublicationControl.Held holder=>if holder=?actor then
       option_map(fun raw=>SourceInstallPublicationControl.mkState SourceParallelInstallBody.Packet raw
        (SourceInstallPublicationControl.Publishing actor)(SourceInstallPublicationControl.completed SourceParallelInstallBody.Packet cell))
        (SourceTypedRefHistory.invoke _ bool actor(SourceTypedRefHistory.Swap(SourceInstallRecordState.Done SourceParallelInstallBody.Packet packet))
         (SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell))else None
     |_=>None end)=Some(next,event))in Run.
   destruct(SourceInstallPublicationControl.ticket SourceParallelInstallBody.Packet cell)as[|holder|holder|];try discriminate.
   destruct(holder=?actor);[|discriminate].
   destruct(SourceTypedRefHistory.invoke _ bool actor(SourceTypedRefHistory.Swap(SourceInstallRecordState.Done SourceParallelInstallBody.Packet packet))
    (SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell))as[raw|]eqn:Invoke;
    cbn[option_map]in Run;[|discriminate].
   injection Run as Next Event;subst next event.
   change(Kind command(SourceTypedRefProtocol.threads raw observer)).
   rewrite(SourceTypedRefThreadFrames.invoke_other _ bool _ actor _ raw Invoke observer Different);exact Before.
Qed.
Lemma replace_at command owner key records index cell next:
 nth_error records index=Some cell->At command owner key records->
 (Kind command(SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)owner)->
  Kind command(SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet next)owner))->
 At command owner key(ExportRoundsSet.set(SourceInstallPublicationControl.State SourceParallelInstallBody.Packet)records index next).
Proof.
 intros Lookup[old[Before Shape]] Preserve;destruct(Nat.eq_dec key index)as[Equal|Different].
 - subst index;rewrite Before in Lookup;injection Lookup as Equal;subst cell;exists next;split.
   + eapply SourceInstallPublicationArray.same;exact Before.
   + apply Preserve;exact Shape.
 - exists old;split;[rewrite SourceInstallPublicationArray.other by exact Different;exact Before|exact Shape].
Qed.
Section Scheduler.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs observer:nat).
Theorem foreign command key before after:
 SourcePromiseCallerForeign.Step mode fuel pins ds hash parts base gate jobs observer before after->
 At command observer key(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared before))->
 At command observer key(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared after)).
Proof.
 intro Run;destruct Run as[s out Foreign Records|
 s actor index cell action next event scheduler Different Calls Free Lookup Allowed Call Physical Records|
 s actor index cell next event scheduler Lookup Call Physical Records|
 s actor index cell reply Different Pending Lookup Reply];intro Before.
 - cbn[SourcePromiseCallerScheduler.shared];rewrite Records;exact Before.
 - change(At command observer key(SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet scheduler));rewrite Records.
   eapply replace_at;[exact Lookup|exact Before|].
   eapply foreign_action;[exact Different|exact Calls|exact Call].
 - change(At command observer key(SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet scheduler));rewrite Records.
   eapply replace_at;[exact Lookup|exact Before|].
   eapply advance_kind;exact Call.
 - exact Before.
Qed.
End Scheduler.
Theorem returned command owner key records cell reply:
 At command owner key records->nth_error records key=Some cell->
 SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)owner=SourceTypedRefProtocol.Returned reply->
 match command with
 |SourcePromiseRecordCall.Peek=>exists value,reply=inl value
 |SourcePromiseRecordCall.Take=>exists answer,reply=inr answer end.
Proof.
 intros[old[Lookup Shape]] Cell Reply;rewrite Cell in Lookup;injection Lookup as Equal;subst old.
 rewrite Reply in Shape;destruct command,reply;cbn[Kind]in Shape;try contradiction;eexists;reflexivity.
Qed.
End SourcePromiseRecordReplyShape.
