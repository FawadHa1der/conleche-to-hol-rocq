(** Owner-selected strengthening of SourceSchedulerQueueActorWriteProgress.
    The existing constructive witnesses and literal instructions are retained;
    the new trace records their owner before projection to generic execution.
    Source-only draft: no compilation or kernel check has yet run. *)
(** Complete an actual source count write inside shared queue execution.
    Invocation, reference ticks, retained-result resumption and caller
    dispatch are explicit; other actors keep their private controls. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorCommands SourceSchedulerQueueActorPaths SourceSchedulerQueueActorCountTicks SourceSchedulerQueueActorCountStageProgress SourceSchedulerQueueActorCountStageTicks SourceSchedulerDeferredLock SourceDeferredStageCallbacks
 SourceSchedulerDeferredCallerState SourceSchedulerDeferredCallerSteps SourceSchedulerCountModifyCaller
 SourceSchedulerActorQuiet SourceSchedulerRawDeferredState SourceSchedulerReadFramedProgress
 SourceDeferredConcurrentRefs SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefThreadFrames SourceDeferredCallerProgram.
From ConLeche Require Import SourceSchedulerReleaseQueueTrace
 SourceSchedulerReleaseQueueCountProgress
 SourceSchedulerReleaseQueueCountTicks.
Unset Implicit Arguments.
Module SourceSchedulerReleaseQueueWrite.
Section Payload.
Context(V:Type)(who:nat).
Definition Others s out:=forall observer,observer<>who->SourceSchedulerQueueActorState.actors V out observer=SourceSchedulerQueueActorState.actors V s observer.
Theorem start hash base gate ds jobs s op next:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceSchedulerCountModifyCaller.program op next)->
 SourceDeferredStageCallbacks.count_permit(SourceDeferredConcurrentRefs.control(SourceSchedulerQueueActorExecution.raw V s))=Some(who,SourceSchedulerCountModifyCaller.callback op)->exists out,
 SourceSchedulerReleaseQueueTrace.Runs V who hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Counting(SourceSchedulerCountModifyCaller.Pending op next) /\
 SourceTypedRefProtocol.threads(SourceSchedulerQueueActorCountTicks.ref V out)who=SourceTypedRefProtocol.WaitingModify(SourceSchedulerCountModifyCaller.callback op) /\ Others s out /\
 SourceSchedulerReadFramedProgress.Stable V(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerQueueActorState.shared V out) /\
 SourceSchedulerReleaseQueueCountTicks.stage V out=SourceSchedulerReleaseQueueCountTicks.stage V s.
Proof.
 intros Valid Quiet At Permit;pose proof(Quiet who)as Ready;unfold SourceSchedulerQueueActorState.caller in Ready;rewrite At in Ready.
 destruct(SourceSchedulerActorQuiet.count_available V who(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerCountModifyCaller.program op next)(SourceTypedRefHistory.ModifyGet(SourceSchedulerCountModifyCaller.callback op)) Ready)as[raw Call].
 set(initial:=SourceSchedulerCountModifyCaller.mkState V(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerCountModifyCaller.Running(SourceSchedulerCountModifyCaller.program op next))).
 set(mid:=SourceSchedulerQueueActorState.select V who s(SourceSchedulerDeferredCallerState.Counting V initial)).
 assert(First:SourceSchedulerReleaseQueueTrace.Step V who hash base gate ds jobs s mid).
 { apply SourceSchedulerReleaseQueueTrace.command;apply SourceSchedulerQueueActorCommands.pure.
   - unfold SourceSchedulerQueueActorState.caller;rewrite At;apply SourceSchedulerDeferredCallerSteps.count_start.
   - rewrite SourceSchedulerQueueActorState.shared_caller;reflexivity. }
 set(invoked:=SourceSchedulerCountModifyCaller.invoked V(SourceSchedulerQueueActorState.shared V s)raw(SourceSchedulerCountModifyCaller.Pending op next)).
 set(out:=SourceSchedulerQueueActorState.select V who mid(SourceSchedulerDeferredCallerState.Counting V invoked)).
 assert(Second:SourceSchedulerReleaseQueueTrace.Step V who hash base gate ds jobs mid out).
 { apply SourceSchedulerReleaseQueueTrace.command;unfold mid;rewrite SourceSchedulerQueueActorState.selected;eapply SourceSchedulerQueueActorCommands.count;[reflexivity|exact Permit|exact Call]. }
 assert(Run:SourceSchedulerReleaseQueueTrace.Runs V who hash base gate ds jobs s out)by(eapply SourceSchedulerReleaseQueueTrace.more;[exact First|eapply SourceSchedulerReleaseQueueTrace.more;[exact Second|constructor]]).
 destruct(SourceSchedulerReleaseQueueTrace.history V who hash base gate ds jobs s out Run Valid Quiet)as[After[AfterQuiet Physical]].
 exists out;split;[exact Run|split;[exact After|split;[exact AfterQuiet|split]]].
 - unfold out;rewrite SourceSchedulerQueueActorPaths.selected;reflexivity.
 - split;[exact(SourceTypedRefThreadFrames.invoke_owner nat unit _ who _ raw Call)|split].
   + intros observer Different;unfold out,mid;repeat rewrite SourceSchedulerQueueActorPaths.other by exact Different;reflexivity.
   + repeat split;reflexivity.
Qed.
Theorem resume hash base gate ds jobs s op next:
 SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Counting(SourceSchedulerCountModifyCaller.Pending op next)->
 SourceTypedRefProtocol.threads(SourceSchedulerQueueActorCountTicks.ref V s)who=SourceTypedRefProtocol.Returned(inr tt)->exists out,
 SourceSchedulerReleaseQueueTrace.Runs V who hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready next /\
 SourceSchedulerQueueActorState.shared V out=SourceSchedulerQueueActorState.shared V s /\ Others s out.
Proof.
 intros At Reply.
 set(resumed:=SourceSchedulerCountModifyCaller.mkState V(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerCountModifyCaller.Running next)).
 set(mid:=SourceSchedulerQueueActorState.select V who s(SourceSchedulerDeferredCallerState.Counting V resumed)).
 assert(First:SourceSchedulerReleaseQueueTrace.Step V who hash base gate ds jobs s mid).
 { apply SourceSchedulerReleaseQueueTrace.command;apply SourceSchedulerQueueActorCommands.pure.
   - unfold SourceSchedulerQueueActorState.caller;rewrite At;apply SourceSchedulerDeferredCallerSteps.count;eapply SourceSchedulerCountModifyCaller.resume;[reflexivity|exact Reply].
   - rewrite SourceSchedulerQueueActorState.shared_caller;reflexivity. }
 set(out:=SourceSchedulerQueueActorState.select V who mid(SourceSchedulerDeferredCallerState.Ready V(SourceSchedulerQueueActorState.shared V s)next)).
 assert(Second:SourceSchedulerReleaseQueueTrace.Step V who hash base gate ds jobs mid out).
 { apply SourceSchedulerReleaseQueueTrace.command;apply SourceSchedulerQueueActorCommands.pure.
   - unfold mid;rewrite SourceSchedulerQueueActorState.selected;apply SourceSchedulerDeferredCallerSteps.count_done;reflexivity.
   - rewrite SourceSchedulerQueueActorState.shared_caller;reflexivity. }
 exists out;split;[eapply SourceSchedulerReleaseQueueTrace.more;[exact First|eapply SourceSchedulerReleaseQueueTrace.more;[exact Second|constructor]]|split].
 - unfold out;rewrite SourceSchedulerQueueActorPaths.selected;reflexivity.
 - split;[reflexivity|intros observer Different;unfold out,mid;repeat rewrite SourceSchedulerQueueActorPaths.other by exact Different;reflexivity].
Qed.
Theorem complete hash base gate ds jobs s op next:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->
 SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceSchedulerCountModifyCaller.program op next)->
 SourceDeferredStageCallbacks.count_permit(SourceDeferredConcurrentRefs.control(SourceSchedulerQueueActorExecution.raw V s))=Some(who,SourceSchedulerCountModifyCaller.callback op)->exists out,
 SourceSchedulerReleaseQueueTrace.Runs V who hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready next /\ Others s out /\
 SourceSchedulerReadFramedProgress.Stable V(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerQueueActorState.shared V out) /\
 SourceSchedulerDeferredLock.advance who(SourceSchedulerReleaseQueueCountTicks.stage V s)=Some(SourceSchedulerReleaseQueueCountTicks.stage V out).
Proof.
 intros Valid Quiet At Permit.
 destruct(start hash base gate ds jobs s op next Valid Quiet At Permit)as[begun[Prefix[Started[StartedQuiet[Pending[Waiting[StartOthers[StartStable StartStage]]]]]]]].
 destruct(SourceSchedulerReleaseQueueCountProgress.pending V who hash base gate ds jobs begun op Started StartedQuiet Waiting)as[ready[Ticks[TickValid[TickQuiet[Reply[TickLocals[TickStable Advance]]]]]]].
 assert(ReadyAt:SourceSchedulerQueueActorState.actors V ready who=SourceSchedulerQueueActorState.Counting(SourceSchedulerCountModifyCaller.Pending op next))by(rewrite TickLocals;exact Pending).
 destruct(resume hash base gate ds jobs ready op next ReadyAt Reply)as[out[Suffix[OutAt[Same OutOthers]]]].
 assert(Run:SourceSchedulerReleaseQueueTrace.Runs V who hash base gate ds jobs s out).
 { eapply SourceSchedulerReleaseQueueTrace.append;[exact Prefix|eapply SourceSchedulerReleaseQueueTrace.append;[exact Ticks|exact Suffix]]. }
 destruct(SourceSchedulerReleaseQueueTrace.history V who hash base gate ds jobs s out Run Valid Quiet)as[After[AfterQuiet Physical]].
 exists out;split;[exact Run|split;[exact After|split;[exact AfterQuiet|split;[exact OutAt|split]]]].
 - intros observer Different;rewrite OutOthers by exact Different;rewrite TickLocals;apply StartOthers;exact Different.
 - split.
   + rewrite Same;eapply SourceSchedulerReadFramedProgress.stable_trans;[exact StartStable|exact TickStable].
   + assert(EndStage:SourceSchedulerReleaseQueueCountTicks.stage V out=SourceSchedulerReleaseQueueCountTicks.stage V ready).
     { unfold SourceSchedulerReleaseQueueCountTicks.stage,SourceSchedulerQueueActorExecution.raw;rewrite Same;reflexivity. }
     rewrite EndStage,<-StartStage;exact Advance.
Qed.
End Payload.
End SourceSchedulerReleaseQueueWrite.
Print Assumptions SourceSchedulerReleaseQueueWrite.complete.
