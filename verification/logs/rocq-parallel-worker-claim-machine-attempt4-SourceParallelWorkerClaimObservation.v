(** Uncompiled source draft. The finite waiting interval is a trace of the
    combined worker-PC machine, including other workers' real stop.get
    primitive steps. Its old record-call history is derived by projection.
    The physical final runtime remains the actual combined runtime; no
    equality with scheduled(initial,final.caller) is claimed for this trace.
    Cursor/count primitives are now selected by the same outer machine.
    Full cursor-bound alignment, saturated wait and install continuation
    still separate this fragment from complete initialized workers. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax.
From ConLeche Require Import SourceStats.
From ConLeche Require Import SourceDeferredBase.
From ConLeche Require Import SourceParallelWorkerClaimMachine.
From ConLeche Require Import SourceParallelCallerMachine.
From ConLeche Require Import SourcePromiseRecordCall.
From ConLeche Require Import SourcePromiseRecordReplyShape.
From ConLeche Require Import SourcePromiseCallerScheduler.
From ConLeche Require Import SourcePromiseCallerForeign.
From ConLeche Require Import SourcePromiseConcreteRecordStep.
From ConLeche Require Import SourcePromiseFineRecordAction.
From ConLeche Require Import SourcePromiseFineSchedulerExecution.
From ConLeche Require Import SourceInstallCallerControl.
From ConLeche Require Import SourceInstallPublicationArray.
From ConLeche Require Import SourceSchedulerQueueActorPacketOrigin.
From ConLeche Require Import SourceSchedulerWorkerControl.
From ConLeche Require Import SourceParallelInstallBody.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelWorkerClaimObservation.
Definition view s control:=SourcePromiseRecordCall.state
 (SourceParallelWorkerClaimMachine.caller s)control.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs sharedId:nat)(noMark:bool)(observer key:nat).
Inductive Interval:SourceParallelWorkerClaimMachine.State->SourceParallelWorkerClaimMachine.State->Prop:=
 |done:forall s,SourceParallelWorkerClaimMachine.Waiting s observer key->Interval s s
 |more:forall s actor mid out,
 SourceParallelWorkerClaimMachine.Waiting s observer key->
 SourceParallelWorkerClaimMachine.Step ds hash base gate jobs sharedId noMark s actor mid->
 SourceParallelWorkerClaimMachine.Waiting mid observer key->Interval mid out->Interval s out.
Theorem interval before after:Interval before after->
 SourcePromiseCallerScheduler.pending(SourceParallelWorkerClaimMachine.caller before)observer=Some key->
 SourcePromiseRecordReplyShape.At SourcePromiseRecordCall.Take observer key(SourceParallelWorkerClaimMachine.records before)->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs observer key
  (view before(SourcePromiseRecordCall.Waiting SourcePromiseRecordCall.Take))
  (view after(SourcePromiseRecordCall.Waiting SourcePromiseRecordCall.Take)) /\
 SourceParallelWorkerClaimMachine.Waiting after observer key /\
 SourcePromiseCallerScheduler.pending(SourceParallelWorkerClaimMachine.caller after)observer=Some key /\
 SourcePromiseRecordReplyShape.At SourcePromiseRecordCall.Take observer key(SourceParallelWorkerClaimMachine.records after).
Proof.
 intro Run;induction Run as[s Wait|s actor mid out Before Primitive Mid Rest IH];intros Pending Shape.
 - split;[constructor|split;[exact Wait|split;assumption]].
 - destruct(SourceParallelWorkerClaimMachine.waiting_projection mode fuel pins ds hash parts base gate jobs sharedId noMark
    s actor mid observer key Primitive Before Mid)as[Same|Foreign].
   + assert(MidPending:SourcePromiseCallerScheduler.pending(SourceParallelWorkerClaimMachine.caller mid)observer=Some key).
     { rewrite Same;exact Pending. }
     assert(MidShape:SourcePromiseRecordReplyShape.At SourcePromiseRecordCall.Take observer key(SourceParallelWorkerClaimMachine.records mid)).
     { unfold SourceParallelWorkerClaimMachine.records;rewrite Same;exact Shape. }
     destruct(IH MidPending MidShape)as[Tail[Last[EndPending EndShape]]];split.
     * unfold view in *;rewrite Same in Tail;exact Tail.
     * split;[exact Last|split;assumption].
   + assert(MidPending:SourcePromiseCallerScheduler.pending(SourceParallelWorkerClaimMachine.caller mid)observer=Some key).
     { rewrite(SourcePromiseCallerForeign.pending mode fuel pins ds hash parts base gate jobs observer _ _ Foreign);exact Pending. }
     assert(MidShape:SourcePromiseRecordReplyShape.At SourcePromiseRecordCall.Take observer key(SourceParallelWorkerClaimMachine.records mid)).
     { eapply SourcePromiseRecordReplyShape.foreign;[exact Foreign|exact Shape]. }
     destruct(IH MidPending MidShape)as[Tail[Last[EndPending EndShape]]];split.
     * eapply SourcePromiseRecordCall.more;[|exact Tail].
       eapply SourcePromiseRecordCall.interleave.
       -- eapply SourcePromiseCallerForeign.actual;exact Foreign.
       -- exact Pending.
       -- exact MidPending.
       -- eapply SourcePromiseCallerForeign.shared;exact Foreign.
     * split;[exact Last|split;assumption].
Qed.
(** Actual computed invocation, selected by the stored outer worker PC,
    discharges entry/shape/pending premises of the interval theorem. *)
Theorem entered s birth timing cont low high next:
 SourceParallelWorkerClaimMachine.workers s observer=Some(SourceParallelWorkerClaimMachine.task birth
  (SourceParallelWorkerClaimMachine.TakeBegin timing cont low high key))->
 SourcePromiseCallerScheduler.pending(SourceParallelWorkerClaimMachine.caller s)observer=None->
 SourcePromiseConcreteRecordStep.run ds hash base gate jobs key(SourcePromiseFineRecordAction.Claim observer)
  (SourceParallelWorkerClaimMachine.scheduler s)=Some next->
 let after:=SourceParallelWorkerClaimMachine.updated s observer
  (SourceParallelWorkerClaimMachine.task birth(SourceParallelWorkerClaimMachine.TakeWaiting timing cont low high key))
  (SourceParallelWorkerClaimMachine.recorded s observer key(SourcePromiseFineRecordAction.Claim observer)next)in
 SourceParallelWorkerClaimMachine.Step ds hash base gate jobs sharedId noMark s observer after /\
 SourcePromiseRecordCall.Step mode fuel pins ds hash parts base gate jobs observer key
  (view s(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
  (view after(SourcePromiseRecordCall.Waiting SourcePromiseRecordCall.Take)) /\
 SourceParallelWorkerClaimMachine.Waiting after observer key /\
 SourcePromiseCallerScheduler.pending(SourceParallelWorkerClaimMachine.caller after)observer=Some key /\
 SourcePromiseRecordReplyShape.At SourcePromiseRecordCall.Take observer key(SourceParallelWorkerClaimMachine.records after).
Proof.
 intros At Free Physical after;split;[eapply SourceParallelWorkerClaimMachine.invoke;eassumption|].
 destruct(SourcePromiseConcreteRecordStep.records ds hash base gate jobs key(SourcePromiseFineRecordAction.Claim observer)
  (SourceParallelWorkerClaimMachine.scheduler s)next Physical)as[cell[out[event[Cell[Call Records]]]]].
 split.
 - unfold after,view,SourceParallelWorkerClaimMachine.caller,SourceParallelWorkerClaimMachine.updated,
   SourceParallelWorkerClaimMachine.recorded;
   cbn[SourceParallelWorkerClaimMachine.common SourceParallelCallerMachine.caller SourceParallelCallerMachine.scheduled].
   eapply SourcePromiseRecordCall.invoke;[exact Free|exact Cell|exact Call|eapply SourcePromiseConcreteRecordStep.actual;exact Physical|exact Records].
 - split.
   + exists birth,timing,cont,low,high;apply SourceParallelWorkerClaimMachine.put_same.
   + split;[apply SourceInstallCallerControl.same|].
     change(SourcePromiseRecordReplyShape.At SourcePromiseRecordCall.Take observer key
      (SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet next)).
     rewrite Records;exists out;split.
     * eapply SourceInstallPublicationArray.same;exact Cell.
     * eapply SourcePromiseRecordReplyShape.invoked_kind;exact Call.
Qed.
(** Decoding consumes the boolean already in this same task's stored PC.
    Its false branch clears the continuation; true enters the installer.
    The original worker control therefore follows without desired-output
    premises. The actual installer execution remains outside this prefix. *)
Theorem consumed s birth timing cont low high answer:
 SourceParallelWorkerClaimMachine.workers s observer=Some(SourceParallelWorkerClaimMachine.task birth
  (SourceParallelWorkerClaimMachine.TakeReply timing cont low high key answer))->
 let after:=SourceParallelWorkerClaimMachine.updated s observer
  (SourceParallelWorkerClaimMachine.task birth(if answer then
   SourceParallelWorkerClaimMachine.InstallBoundary timing cont low high key else
   SourceParallelWorkerClaimMachine.Loop timing None low high))
  (SourceParallelWorkerClaimMachine.common s)in
 SourceParallelWorkerClaimMachine.Step ds hash base gate jobs sharedId noMark s observer after /\
 SourceSchedulerWorkerControl.advance SourceStats.WStats(length ds)
  (SourceSchedulerWorkerControl.mkState SourceStats.WStats timing cont low high(SourceSchedulerWorkerControl.Take key))
  (SourceSchedulerWorkerControl.Taken SourceStats.WStats answer)=Some
  (if answer then SourceSchedulerWorkerControl.mkState SourceStats.WStats timing cont low high(SourceSchedulerWorkerControl.Install key)
   else SourceSchedulerWorkerControl.mkState SourceStats.WStats timing None low high SourceSchedulerWorkerControl.Choose) /\
 SourceParallelWorkerClaimMachine.common after=SourceParallelWorkerClaimMachine.common s.
Proof.
 intros At after;split;[apply SourceParallelWorkerClaimMachine.consume;exact At|].
 split;[destruct answer;reflexivity|reflexivity].
Qed.
End Program.
End SourceParallelWorkerClaimObservation.
