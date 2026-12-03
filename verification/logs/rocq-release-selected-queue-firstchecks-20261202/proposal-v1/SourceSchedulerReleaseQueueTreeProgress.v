(** Owner-selected strengthening of SourceSchedulerQueueActorTreeProgress.
    The existing constructive witnesses and literal instructions are retained;
    the new trace records their owner before projection to generic execution.
    Source-only draft: no compilation or kernel check has yet run. *)
(** Complete source tree instructions in simultaneous queue execution.
    Their actual callbacks determine retained replies and continuations;
    the writer release advances the critical control exactly once. *)
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution SourceSchedulerQueueActorCommands
 SourceSchedulerQueueActorPaths SourceSchedulerQueueActorPhysicalHistory SourceSchedulerQueueActorCountTicks
 SourceSchedulerQueueActorTreeTicks SourceSchedulerQueueActorTreeInstruction SourceSchedulerActorQuiet
 SourceSchedulerTreeModifyCaller SourceSchedulerDeferredCallerState SourceSchedulerDeferredCallerSteps
 SourceSchedulerRawDeferredState SourceDeferredConcurrentRefs SourceDeferredTreeModifyOnly SourceDeferredStageCallbacks
 SourceTypedRefHistory SourceTypedRefProtocol SourceTypedRefThreadFrames SourceSchedulerDeferredLock SourceTreeCore SourceDeferredRefCalls.
From ConLeche Require Import SourceSchedulerReleaseQueueTrace
 SourceSchedulerReleaseQueueTreeTicks.
Unset Implicit Arguments.
Module SourceSchedulerReleaseQueueTreeProgress.
Section Payload.
Context(V:Type)(who:nat).
Definition Others s out:=forall observer,observer<>who->SourceSchedulerQueueActorState.actors V out observer=SourceSchedulerQueueActorState.actors V s observer.
Theorem start hash base gate ds jobs s op next:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->SourceDeferredTreeModifyOnly.Only(SourceSchedulerQueueActorExecution.raw V s)->
 SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceSchedulerQueueActorTreeInstruction.program op next)->
 SourceDeferredStageCallbacks.tree_permit(SourceDeferredConcurrentRefs.control(SourceSchedulerQueueActorExecution.raw V s))=Some(who,SourceSchedulerQueueActorTreeInstruction.callback op)->exists out,
 SourceSchedulerReleaseQueueTrace.Runs V who hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Tree(SourceSchedulerQueueActorTreeInstruction.pending op next) /\ SourceTypedRefProtocol.threads(SourceSchedulerReleaseQueueTreeTicks.ref V out)who=SourceTypedRefProtocol.WaitingModify(SourceSchedulerQueueActorTreeInstruction.callback op) /\
 Others s out /\ SourceSchedulerReleaseQueueTreeTicks.Stable V(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerQueueActorState.shared V out) /\ SourceSchedulerReleaseQueueTreeTicks.stage V out=SourceSchedulerReleaseQueueTreeTicks.stage V s /\ SourceDeferredTreeModifyOnly.Only(SourceSchedulerQueueActorExecution.raw V out).
Proof.
 intros Valid Quiet Only At Permit;pose proof(Quiet who)as Ready;unfold SourceSchedulerQueueActorState.caller in Ready;rewrite At in Ready.
 destruct(SourceSchedulerActorQuiet.tree_available V who(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerQueueActorTreeInstruction.program op next)(SourceTypedRefHistory.ModifyGet(SourceSchedulerQueueActorTreeInstruction.callback op))Ready)as[raw Call].
 set(initial:=SourceSchedulerTreeModifyCaller.mkState V(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerTreeModifyCaller.Running(SourceSchedulerQueueActorTreeInstruction.program op next))).
 set(mid:=SourceSchedulerQueueActorState.select V who s(SourceSchedulerDeferredCallerState.Tree V initial)).
 assert(First:SourceSchedulerReleaseQueueTrace.Step V who hash base gate ds jobs s mid).
 { apply SourceSchedulerReleaseQueueTrace.command;apply SourceSchedulerQueueActorCommands.pure.
   - unfold SourceSchedulerQueueActorState.caller;rewrite At;apply SourceSchedulerQueueActorTreeInstruction.started.
   - rewrite SourceSchedulerQueueActorState.shared_caller;reflexivity. }
 set(invoked:=SourceSchedulerTreeModifyCaller.invoked V(SourceSchedulerQueueActorState.shared V s)raw(SourceSchedulerQueueActorTreeInstruction.pending op next)).
 set(out:=SourceSchedulerQueueActorState.select V who mid(SourceSchedulerDeferredCallerState.Tree V invoked)).
 assert(Second:SourceSchedulerReleaseQueueTrace.Step V who hash base gate ds jobs mid out).
 { apply SourceSchedulerReleaseQueueTrace.command;unfold mid;rewrite SourceSchedulerQueueActorState.selected;eapply SourceSchedulerQueueActorTreeInstruction.called;[reflexivity|exact Permit|exact Call]. }
 assert(Run:SourceSchedulerReleaseQueueTrace.Runs V who hash base gate ds jobs s out)by(eapply SourceSchedulerReleaseQueueTrace.more;[exact First|eapply SourceSchedulerReleaseQueueTrace.more;[exact Second|constructor]]).
 destruct(SourceSchedulerReleaseQueueTrace.history V who hash base gate ds jobs s out Run Valid Quiet)as[After[AfterQuiet Physical]].
 exists out;split;[exact Run|split;[exact After|split;[exact AfterQuiet|split]]].
 - unfold out;rewrite SourceSchedulerQueueActorPaths.selected;reflexivity.
 - split;[exact(SourceTypedRefThreadFrames.invoke_owner SourceTreeCore.Tree SourceDeferredRefCalls.Reply _ who _ raw Call)|split].
   + intros observer Different;unfold out,mid;repeat rewrite SourceSchedulerQueueActorPaths.other by exact Different;reflexivity.
   + split;[repeat split;reflexivity|split;[reflexivity|exact(SourceSchedulerReleaseQueueTrace.only V who hash base gate ds jobs s out Run Valid Quiet Only)]].
Qed.
Theorem resume hash base gate ds jobs s op next value:
 SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Tree(SourceSchedulerQueueActorTreeInstruction.pending op next)->SourceTypedRefProtocol.threads(SourceSchedulerReleaseQueueTreeTicks.ref V s)who=SourceTypedRefProtocol.Returned(inr(SourceSchedulerQueueActorTreeInstruction.reply op value))->exists out,
 SourceSchedulerReleaseQueueTrace.Runs V who hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(next(SourceSchedulerQueueActorTreeInstruction.reply op value)) /\
 SourceSchedulerQueueActorState.shared V out=SourceSchedulerQueueActorState.shared V s /\ Others s out.
Proof.
 intros At Reply;set(resumed:=SourceSchedulerTreeModifyCaller.mkState V(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerTreeModifyCaller.Running(next(SourceSchedulerQueueActorTreeInstruction.reply op value)))).
 set(mid:=SourceSchedulerQueueActorState.select V who s(SourceSchedulerDeferredCallerState.Tree V resumed)).
 assert(First:SourceSchedulerReleaseQueueTrace.Step V who hash base gate ds jobs s mid).
 { apply SourceSchedulerReleaseQueueTrace.command;apply SourceSchedulerQueueActorCommands.pure.
   - unfold SourceSchedulerQueueActorState.caller;rewrite At;eapply SourceSchedulerQueueActorTreeInstruction.resumed;[reflexivity|exact Reply].
   - rewrite SourceSchedulerQueueActorState.shared_caller;reflexivity. }
 set(out:=SourceSchedulerQueueActorState.select V who mid(SourceSchedulerDeferredCallerState.Ready V(SourceSchedulerQueueActorState.shared V s)(next(SourceSchedulerQueueActorTreeInstruction.reply op value)))).
 assert(Second:SourceSchedulerReleaseQueueTrace.Step V who hash base gate ds jobs mid out).
 { apply SourceSchedulerReleaseQueueTrace.command;apply SourceSchedulerQueueActorCommands.pure.
   - unfold mid;rewrite SourceSchedulerQueueActorState.selected;apply SourceSchedulerDeferredCallerSteps.tree_done;reflexivity.
   - rewrite SourceSchedulerQueueActorState.shared_caller;reflexivity. }
 exists out;split;[eapply SourceSchedulerReleaseQueueTrace.more;[exact First|eapply SourceSchedulerReleaseQueueTrace.more;[exact Second|constructor]]|split].
 - unfold out;rewrite SourceSchedulerQueueActorPaths.selected;reflexivity.
 - split;[reflexivity|intros observer Different;unfold out,mid;repeat rewrite SourceSchedulerQueueActorPaths.other by exact Different;reflexivity].
Qed.
Theorem complete hash base gate ds jobs s op next:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->SourceDeferredTreeModifyOnly.Only(SourceSchedulerQueueActorExecution.raw V s)->
 SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceSchedulerQueueActorTreeInstruction.program op next)->SourceDeferredStageCallbacks.tree_permit(SourceDeferredConcurrentRefs.control(SourceSchedulerQueueActorExecution.raw V s))=Some(who,SourceSchedulerQueueActorTreeInstruction.callback op)->exists out,
 SourceSchedulerReleaseQueueTrace.Runs V who hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(next(SourceSchedulerQueueActorTreeInstruction.reply op(SourceSchedulerReleaseQueueTreeTicks.value V s))) /\ Others s out /\
 SourceSchedulerReleaseQueueTreeTicks.Stable V(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerQueueActorState.shared V out) /\ SourceSchedulerDeferredLock.advance who(SourceSchedulerReleaseQueueTreeTicks.stage V s)=Some(SourceSchedulerReleaseQueueTreeTicks.stage V out).
Proof.
 intros Valid Quiet Only At Permit.
 destruct(start hash base gate ds jobs s op next Valid Quiet Only At Permit)as[begun[Prefix[Started[StartedQuiet[Pending[Waiting[StartOthers[StartStable[StartStage StartedOnly]]]]]]]]].
 destruct(SourceSchedulerReleaseQueueTreeTicks.two V who hash base gate ds jobs begun who(SourceSchedulerQueueActorTreeInstruction.callback op)Started StartedQuiet StartedOnly Waiting)as[ready[Ticks[TickValid[TickQuiet[Reply[TickLocals[TickStable Advance]]]]]]].
 rewrite<-(SourceSchedulerQueueActorTreeInstruction.computed op(SourceSchedulerReleaseQueueTreeTicks.value V begun))in Reply.
 assert(ReadyAt:SourceSchedulerQueueActorState.actors V ready who=SourceSchedulerQueueActorState.Tree(SourceSchedulerQueueActorTreeInstruction.pending op next))by(rewrite TickLocals;exact Pending).
 destruct(resume hash base gate ds jobs ready op next(SourceSchedulerReleaseQueueTreeTicks.value V begun)ReadyAt Reply)as[out[Suffix[OutAt[Same OutOthers]]]].
 assert(Run:SourceSchedulerReleaseQueueTrace.Runs V who hash base gate ds jobs s out)by(eapply SourceSchedulerReleaseQueueTrace.append;[exact Prefix|eapply SourceSchedulerReleaseQueueTrace.append;[exact Ticks|exact Suffix]]).
 destruct(SourceSchedulerReleaseQueueTrace.history V who hash base gate ds jobs s out Run Valid Quiet)as[After[AfterQuiet Physical]].
 assert(StartValue:SourceSchedulerReleaseQueueTreeTicks.value V begun=SourceSchedulerReleaseQueueTreeTicks.value V s)by(unfold SourceSchedulerReleaseQueueTreeTicks.value;rewrite StartStage;reflexivity).
 rewrite StartValue in OutAt.
 exists out;split;[exact Run|split;[exact After|split;[exact AfterQuiet|split;[exact OutAt|split]]]].
 - intros observer Different;rewrite OutOthers by exact Different;rewrite TickLocals;apply StartOthers;exact Different.
 - split;[rewrite Same;eapply SourceSchedulerReleaseQueueTreeTicks.stable_trans;[exact StartStable|exact TickStable]|].
   assert(EndStage:SourceSchedulerReleaseQueueTreeTicks.stage V out=SourceSchedulerReleaseQueueTreeTicks.stage V ready)by(unfold SourceSchedulerReleaseQueueTreeTicks.stage,SourceSchedulerQueueActorExecution.raw;rewrite Same;reflexivity).
   rewrite EndStage,<-StartStage;exact Advance.
Qed.
End Payload.
End SourceSchedulerReleaseQueueTreeProgress.
Print Assumptions SourceSchedulerReleaseQueueTreeProgress.complete.
