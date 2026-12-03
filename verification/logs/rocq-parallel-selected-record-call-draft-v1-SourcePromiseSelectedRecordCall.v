(** Source-only consumer of the stored record-PC primitive machine.
    A finite interval starts with the owner's actual invocation, permits
    selected physical steps while that owner waits, and ends when that
    owner consumes the actual reply. The old typed RecordCall trace and
    worker Claim are derived. No completed call, expected answer, ambient
    step or output-record equation is an input.
    This is not a liveness theorem. The enclosing nextReady/worker/Main PC
    must still enter this interval and consume its result; native identity
    and complete driver initialization remain separate. *)
From Stdlib Require Import Lists.List.
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import Syntax.
From ConLeche Require Import SourceDeferredBase.
From ConLeche Require Import SourcePromiseSelectedRecordInstructions.
From ConLeche Require Import SourcePromiseConcreteRecordStep.
From ConLeche Require Import SourcePromiseRecordReplyShape.
From ConLeche Require Import SourcePromiseRecordCall.
From ConLeche Require Import SourcePromiseCallerScheduler.
From ConLeche Require Import SourcePromiseCallerForeign.
From ConLeche Require Import SourcePromiseFineSchedulerExecution.
From ConLeche Require Import SourcePromiseFineRecordAction.
From ConLeche Require Import SourceParallelInstallBody.
From ConLeche Require Import SourceInstallCallerControl.
From ConLeche Require Import SourceInstallPublicationControl.
From ConLeche Require Import SourceInstallPublicationArray.
From ConLeche Require Import SourceInstallRecordState.
From ConLeche Require Import SourceTypedRefProtocol.
From ConLeche Require Import SourceSchedulerQueueActorPacketOrigin.
From ConLeche Require Import SourceParallelCallerMachine.
From ConLeche Require Import SourceParallelReadWorkerProgram.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseSelectedRecordCall.
Definition operation command:=match command with
 |SourcePromiseRecordCall.Peek=>SourcePromiseSelectedRecordInstructions.ReadRecord
 |SourcePromiseRecordCall.Take=>SourcePromiseSelectedRecordInstructions.ClaimRecord end.
Definition view s control:=SourcePromiseRecordCall.state(SourcePromiseSelectedRecordInstructions.machine s)control.
Definition waiting s owner command key:=
 SourcePromiseSelectedRecordInstructions.controls s owner=SourcePromiseSelectedRecordInstructions.Waiting(operation command)key.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Lemma invoked command before after:
 SourcePromiseSelectedRecordInstructions.Step mode fuel pins ds hash parts base gate jobs before owner after->
 SourcePromiseSelectedRecordInstructions.controls before owner=SourcePromiseSelectedRecordInstructions.Invoke(operation command)key->
 SourcePromiseRecordCall.Step mode fuel pins ds hash parts base gate jobs owner key
  (view before(SourcePromiseRecordCall.Begin command))(view after(SourcePromiseRecordCall.Waiting command)) /\
 waiting after owner command key /\
 SourcePromiseCallerScheduler.pending(SourcePromiseSelectedRecordInstructions.machine after)owner=Some key /\
 SourcePromiseRecordReplyShape.At command owner key
  (SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared(SourcePromiseSelectedRecordInstructions.machine after))).
Proof.
 intro Run;destruct Run as[s actor op index action scheduler At Select Free Physical|
 s actor op index scheduler At Pending Physical|s actor op index cell reply At Pending Cell Answer];intro Begin.
 - rewrite Begin in At;injection At as Op Key;subst op index.
   assert(Action:action=SourcePromiseRecordCall.action command actor).
   { destruct command;cbn[operation SourcePromiseSelectedRecordInstructions.choose]in Select;
     injection Select as Equal;subst action;reflexivity. }
   subst action.
   destruct(SourcePromiseConcreteRecordStep.records ds hash base gate jobs key
    (SourcePromiseRecordCall.action command actor)
    (SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourcePromiseSelectedRecordInstructions.machine s))))scheduler Physical)
    as[cell[next[event[Cell[Call Records]]]]].
   split.
   + unfold view;cbn[SourcePromiseSelectedRecordInstructions.machine SourcePromiseSelectedRecordInstructions.advanced].
     eapply SourcePromiseRecordCall.invoke;[exact Free|exact Cell|exact Call|eapply SourcePromiseConcreteRecordStep.actual;exact Physical|exact Records].
   + split;[unfold waiting;apply SourcePromiseSelectedRecordInstructions.put_same|split].
     * apply SourceInstallCallerControl.same.
     * change(SourcePromiseRecordReplyShape.At command actor key
        (SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet scheduler)).
       rewrite Records;exists next;split.
       -- eapply SourceInstallPublicationArray.same;exact Cell.
       -- eapply SourcePromiseRecordReplyShape.invoked_kind;exact Call.
 - rewrite Begin in At;discriminate.
 - rewrite Begin in At;discriminate.
Qed.
Lemma waiting_foreign command before actor after:
 SourcePromiseSelectedRecordInstructions.Step mode fuel pins ds hash parts base gate jobs before actor after->
 waiting before owner command key->waiting after owner command key->
 SourcePromiseCallerForeign.Step mode fuel pins ds hash parts base gate jobs owner
  (SourcePromiseSelectedRecordInstructions.machine before)(SourcePromiseSelectedRecordInstructions.machine after).
Proof.
 intros Run Before After;pose proof Run as Saved;destruct Run as[
 s actor op index action scheduler At Select Free Physical|
 s actor op index scheduler At Pending Physical|
 s actor op index cell reply At Pending Cell Answer].
 - assert(Different:owner<>actor).
   { intro Equal;subst actor;unfold waiting in Before;rewrite Before in At;discriminate. }
   eapply SourcePromiseSelectedRecordInstructions.foreign;[exact Saved|exact Different].
 - eapply SourcePromiseConcreteRecordStep.foreign_tick;exact Physical.
 - assert(Different:owner<>actor).
   { intro Equal;subst actor;unfold waiting in After;
     change(SourcePromiseSelectedRecordInstructions.put(SourcePromiseSelectedRecordInstructions.controls s)owner
      (SourcePromiseSelectedRecordInstructions.Replied op index reply)owner=
      SourcePromiseSelectedRecordInstructions.Waiting(operation command)key)in After.
     rewrite SourcePromiseSelectedRecordInstructions.put_same in After;discriminate. }
   eapply SourcePromiseSelectedRecordInstructions.foreign;[exact Saved|exact Different].
Qed.
Inductive Interval(command:SourcePromiseRecordCall.Command):
 SourcePromiseSelectedRecordInstructions.State->SourcePromiseSelectedRecordInstructions.State->Prop:=
 |done:forall s,waiting s owner command key->Interval command s s
 |more:forall s actor mid out,
   waiting s owner command key->
   SourcePromiseSelectedRecordInstructions.Step mode fuel pins ds hash parts base gate jobs s actor mid->
   waiting mid owner command key->Interval command mid out->Interval command s out.
Theorem interval command before after:Interval command before after->
 SourcePromiseCallerScheduler.pending(SourcePromiseSelectedRecordInstructions.machine before)owner=Some key->
 SourcePromiseRecordReplyShape.At command owner key
  (SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared(SourcePromiseSelectedRecordInstructions.machine before)))->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
  (view before(SourcePromiseRecordCall.Waiting command))(view after(SourcePromiseRecordCall.Waiting command)) /\
 waiting after owner command key /\
 SourcePromiseCallerScheduler.pending(SourcePromiseSelectedRecordInstructions.machine after)owner=Some key /\
 SourcePromiseRecordReplyShape.At command owner key
  (SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared(SourcePromiseSelectedRecordInstructions.machine after))).
Proof.
 intro Run;induction Run as[s Waiting|s actor mid out Before Primitive Mid Rest IH];intros Pending Shape.
 - split;[constructor|split;[exact Waiting|split;assumption]].
 - pose proof(waiting_foreign command s actor mid Primitive Before Mid)as Foreign.
   assert(MidPending:SourcePromiseCallerScheduler.pending(SourcePromiseSelectedRecordInstructions.machine mid)owner=Some key).
   { rewrite(SourcePromiseCallerForeign.pending mode fuel pins ds hash parts base gate jobs owner _ _ Foreign);exact Pending. }
   assert(MidShape:SourcePromiseRecordReplyShape.At command owner key
    (SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared(SourcePromiseSelectedRecordInstructions.machine mid)))).
   { eapply SourcePromiseRecordReplyShape.foreign;[exact Foreign|exact Shape]. }
   destruct(IH MidPending MidShape)as[Tail[Last[LastPending LastShape]]];split.
   + eapply SourcePromiseRecordCall.more;[|exact Tail].
     eapply SourcePromiseRecordCall.interleave.
     * eapply SourcePromiseCallerForeign.actual;exact Foreign.
     * exact Pending.
     * exact MidPending.
     * eapply SourcePromiseCallerForeign.shared;exact Foreign.
   + split;[exact Last|split;assumption].
Qed.
Lemma returned command before after raw:
 SourcePromiseSelectedRecordInstructions.Step mode fuel pins ds hash parts base gate jobs before owner after->
 waiting before owner command key->
 SourcePromiseSelectedRecordInstructions.controls after owner=SourcePromiseSelectedRecordInstructions.Replied(operation command)key raw->
 SourcePromiseRecordReplyShape.At command owner key
  (SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared(SourcePromiseSelectedRecordInstructions.machine before)))->
 exists answer,
 SourcePromiseRecordCall.Step mode fuel pins ds hash parts base gate jobs owner key
  (view before(SourcePromiseRecordCall.Waiting command))(view after(SourcePromiseRecordCall.Done answer)) /\
 match command with
 |SourcePromiseRecordCall.Peek=>exists value,raw=inl value /\ answer=SourcePromiseRecordCall.Peeked(SourceInstallRecordState.peek SourceParallelInstallBody.Packet value)
 |SourcePromiseRecordCall.Take=>exists value,raw=inr value /\ answer=SourcePromiseRecordCall.Taken value end.
Proof.
 intro Run;destruct Run as[s actor op index action scheduler At Select Free Physical|
 s actor op index scheduler At Pending Physical|s actor op index cell reply At Pending Cell Answer];
 intros Before Last Shape;unfold waiting in Before.
 - rewrite Before in At;discriminate.
 - change(SourcePromiseSelectedRecordInstructions.put(SourcePromiseSelectedRecordInstructions.controls s)actor
    (SourcePromiseSelectedRecordInstructions.Waiting op index)actor=
    SourcePromiseSelectedRecordInstructions.Replied(operation command)key raw)in Last.
   rewrite SourcePromiseSelectedRecordInstructions.put_same in Last;discriminate.
 - rewrite Before in At;injection At as Op Key;subst op index.
   change(SourcePromiseSelectedRecordInstructions.put(SourcePromiseSelectedRecordInstructions.controls s)actor
    (SourcePromiseSelectedRecordInstructions.Replied(operation command)key reply)actor=
    SourcePromiseSelectedRecordInstructions.Replied(operation command)key raw)in Last.
   rewrite SourcePromiseSelectedRecordInstructions.put_same in Last;injection Last as Equal;subst reply.
   pose proof(SourcePromiseRecordReplyShape.returned command actor key _ cell raw Shape Cell Answer)as Kind.
   destruct command;destruct Kind as[value Equal];subst raw.
   + exists(SourcePromiseRecordCall.Peeked(SourceInstallRecordState.peek SourceParallelInstallBody.Packet value));split.
     * eapply SourcePromiseRecordCall.peek_returned;[exact Pending|exact Cell|exact Answer].
     * exists value;split;reflexivity.
   + exists(SourcePromiseRecordCall.Taken value);split.
     * eapply SourcePromiseRecordCall.take_returned;[exact Pending|exact Cell|exact Answer].
     * exists value;split;reflexivity.
Qed.
Theorem completed command before invokedState awaiting after raw:
 SourcePromiseSelectedRecordInstructions.controls before owner=SourcePromiseSelectedRecordInstructions.Invoke(operation command)key->
 SourcePromiseSelectedRecordInstructions.Step mode fuel pins ds hash parts base gate jobs before owner invokedState->
 Interval command invokedState awaiting->
 SourcePromiseSelectedRecordInstructions.Step mode fuel pins ds hash parts base gate jobs awaiting owner after->
 SourcePromiseSelectedRecordInstructions.controls after owner=SourcePromiseSelectedRecordInstructions.Replied(operation command)key raw->
 exists answer,
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
  (view before(SourcePromiseRecordCall.Begin command))(view after(SourcePromiseRecordCall.Done answer)) /\
 match command with
 |SourcePromiseRecordCall.Peek=>exists value,raw=inl value /\ answer=SourcePromiseRecordCall.Peeked(SourceInstallRecordState.peek SourceParallelInstallBody.Packet value)
 |SourcePromiseRecordCall.Take=>exists value,raw=inr value /\ answer=SourcePromiseRecordCall.Taken value end.
Proof.
 intros Begin First Middle Last Replied.
 destruct(invoked command before invokedState First Begin)as[Entry[Waiting[Pending Shape]]].
 destruct(interval command invokedState awaiting Middle Pending Shape)as[Body[At[PendingOut ShapeOut]]].
 destruct(returned command awaiting after raw Last At Replied ShapeOut)as[answer[Finish Value]].
 exists answer;split;[|exact Value].
 eapply SourcePromiseRecordCall.more;[exact Entry|].
 assert(Append:forall s mid out,SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key s mid->
  SourcePromiseRecordCall.Step mode fuel pins ds hash parts base gate jobs owner key mid out->
  SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key s out).
 { intros s mid out Run;induction Run;intro Final.
   - eapply SourcePromiseRecordCall.more;[exact Final|constructor].
   - eapply SourcePromiseRecordCall.more;[exact H|apply IHRun;exact Final]. }
 eapply Append;[exact Body|exact Finish].
Qed.
(** The outer runtime keeps its exact non-caller fields by scheduled; the
    boolean is read from the actual stored Replied PC, not supplied as a
    desired semantic result. No lane parameter occurs in Claim itself. *)
Theorem worker_claim before invokedState awaiting after raw runtime:
 SourceParallelCallerMachine.caller SourceParallelReadWorkerProgram.Value runtime=
  SourcePromiseSelectedRecordInstructions.machine before->
 SourcePromiseSelectedRecordInstructions.controls before owner=SourcePromiseSelectedRecordInstructions.Invoke SourcePromiseSelectedRecordInstructions.ClaimRecord key->
 SourcePromiseSelectedRecordInstructions.Step mode fuel pins ds hash parts base gate jobs before owner invokedState->
 Interval SourcePromiseRecordCall.Take invokedState awaiting->
 SourcePromiseSelectedRecordInstructions.Step mode fuel pins ds hash parts base gate jobs awaiting owner after->
 SourcePromiseSelectedRecordInstructions.controls after owner=SourcePromiseSelectedRecordInstructions.Replied SourcePromiseSelectedRecordInstructions.ClaimRecord key raw->
 exists answer,raw=inr answer /\
 SourceParallelReadWorkerProgram.Claim mode fuel pins ds hash parts base gate jobs owner key runtime
  (SourceParallelCallerMachine.scheduled SourceParallelReadWorkerProgram.Value runtime(SourcePromiseSelectedRecordInstructions.machine after))answer.
Proof.
 intros Same Begin First Middle Last Replied.
 destruct(completed SourcePromiseRecordCall.Take before invokedState awaiting after raw Begin First Middle Last Replied)
  as[answer[Run[value[Raw Value]]]];subst answer.
 exists value;split;[exact Raw|split].
 - change(SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
    (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller SourceParallelReadWorkerProgram.Value runtime)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
    (view after(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken value)))).
   rewrite Same;exact Run.
 - reflexivity.
Qed.
(** The literal absent-array branch returns false without fabricating a
    reference reply or a selected physical operation. *)
Theorem missing_claim runtime:
 nth_error(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared
  (SourceParallelCallerMachine.caller SourceParallelReadWorkerProgram.Value runtime)))key=None->
 SourceParallelReadWorkerProgram.Claim mode fuel pins ds hash parts base gate jobs owner key runtime runtime false.
Proof.
 intro Missing;split.
 - eapply SourcePromiseRecordCall.more.
   + apply SourcePromiseRecordCall.missing;exact Missing.
   + constructor.
 - symmetry;apply SourceParallelCallerMachine.same.
Qed.
End Program.
End SourcePromiseSelectedRecordCall.
