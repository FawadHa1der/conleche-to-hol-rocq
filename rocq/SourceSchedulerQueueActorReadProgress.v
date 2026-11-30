(** Complete an actual source count read inside shared queue execution.
    Invocation, reference ticks, retained-result resumption and caller
    dispatch are explicit; other actors keep their private controls. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorCommands SourceSchedulerQueueActorPaths SourceSchedulerQueueActorCountTicks
 SourceSchedulerDeferredCallerState SourceSchedulerDeferredCallerSteps SourceSchedulerCountReadCaller
 SourceSchedulerActorQuiet SourceSchedulerRawDeferredState SourceSchedulerReadFramedProgress
 SourceDeferredConcurrentRefs SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefThreadFrames SourceDeferredCallerProgram.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorReadProgress.
Section Payload.
Context(V:Type)(who:nat).
Definition Others s out:=forall observer,observer<>who->SourceSchedulerQueueActorState.actors V out observer=SourceSchedulerQueueActorState.actors V s observer.
Theorem start hash base gate ds jobs s next:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.ReadCount next)->exists out,
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Reading(SourceSchedulerCountReadCaller.Pending next) /\
 SourceTypedRefProtocol.threads(SourceSchedulerQueueActorCountTicks.ref V out)who=SourceTypedRefProtocol.WaitingGet /\ Others s out /\
 SourceSchedulerReadFramedProgress.Stable V(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerQueueActorState.shared V out).
Proof.
 intros Valid Quiet At;pose proof(Quiet who)as Ready;unfold SourceSchedulerQueueActorState.caller in Ready;rewrite At in Ready.
 destruct(SourceSchedulerActorQuiet.count_available V who(SourceSchedulerQueueActorState.shared V s)(SourceDeferredCallerProgram.ReadCount next)SourceTypedRefHistory.Get Ready)as[raw Call].
 set(initial:=SourceSchedulerCountReadCaller.mkState V(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerCountReadCaller.Running(SourceDeferredCallerProgram.ReadCount next))).
 set(mid:=SourceSchedulerQueueActorState.select V who s(SourceSchedulerDeferredCallerState.Reading V initial)).
 assert(First:SourceSchedulerQueueActorExecution.Step V hash base gate ds jobs s mid).
 { apply SourceSchedulerQueueActorExecution.command;apply SourceSchedulerQueueActorCommands.pure.
   - unfold SourceSchedulerQueueActorState.caller;rewrite At;apply SourceSchedulerDeferredCallerSteps.read_start.
   - rewrite SourceSchedulerQueueActorState.shared_caller;reflexivity. }
 set(invoked:=SourceSchedulerCountReadCaller.invoked V(SourceSchedulerQueueActorState.shared V s)raw next).
 set(out:=SourceSchedulerQueueActorState.select V who mid(SourceSchedulerDeferredCallerState.Reading V invoked)).
 assert(Second:SourceSchedulerQueueActorExecution.Step V hash base gate ds jobs mid out).
 { apply SourceSchedulerQueueActorExecution.command;unfold mid;rewrite SourceSchedulerQueueActorState.selected;eapply SourceSchedulerQueueActorCommands.read;[reflexivity|exact Call]. }
 assert(Run:SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s out)by(eapply SourceSchedulerQueueActorExecution.more;[exact First|eapply SourceSchedulerQueueActorExecution.more;[exact Second|constructor]]).
 destruct(SourceSchedulerQueueActorExecution.history V hash base gate ds jobs s out Run Valid Quiet)as[After[AfterQuiet Physical]].
 exists out;split;[exact Run|split;[exact After|split;[exact AfterQuiet|split]]].
 - unfold out;rewrite SourceSchedulerQueueActorPaths.selected;reflexivity.
 - split;[exact(SourceTypedRefThreadFrames.invoke_owner nat unit _ who _ raw Call)|split].
   + intros observer Different;unfold out,mid;repeat rewrite SourceSchedulerQueueActorPaths.other by exact Different;reflexivity.
   + repeat split;reflexivity.
Qed.
Theorem resume hash base gate ds jobs s next value:
 SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Reading(SourceSchedulerCountReadCaller.Pending next)->
 SourceTypedRefProtocol.threads(SourceSchedulerQueueActorCountTicks.ref V s)who=SourceTypedRefProtocol.Returned(inl value)->exists out,
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(next value) /\
 SourceSchedulerQueueActorState.shared V out=SourceSchedulerQueueActorState.shared V s /\ Others s out.
Proof.
 intros At Reply.
 set(resumed:=SourceSchedulerCountReadCaller.mkState V(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerCountReadCaller.Running(next value))).
 set(mid:=SourceSchedulerQueueActorState.select V who s(SourceSchedulerDeferredCallerState.Reading V resumed)).
 assert(First:SourceSchedulerQueueActorExecution.Step V hash base gate ds jobs s mid).
 { apply SourceSchedulerQueueActorExecution.command;apply SourceSchedulerQueueActorCommands.pure.
   - unfold SourceSchedulerQueueActorState.caller;rewrite At;apply SourceSchedulerDeferredCallerSteps.read;eapply SourceSchedulerCountReadCaller.resume;[reflexivity|exact Reply].
   - rewrite SourceSchedulerQueueActorState.shared_caller;reflexivity. }
 set(out:=SourceSchedulerQueueActorState.select V who mid(SourceSchedulerDeferredCallerState.Ready V(SourceSchedulerQueueActorState.shared V s)(next value))).
 assert(Second:SourceSchedulerQueueActorExecution.Step V hash base gate ds jobs mid out).
 { apply SourceSchedulerQueueActorExecution.command;apply SourceSchedulerQueueActorCommands.pure.
   - unfold mid;rewrite SourceSchedulerQueueActorState.selected;apply SourceSchedulerDeferredCallerSteps.read_done;reflexivity.
   - rewrite SourceSchedulerQueueActorState.shared_caller;reflexivity. }
 exists out;split;[eapply SourceSchedulerQueueActorExecution.more;[exact First|eapply SourceSchedulerQueueActorExecution.more;[exact Second|constructor]]|split].
 - unfold out;rewrite SourceSchedulerQueueActorPaths.selected;reflexivity.
 - split;[reflexivity|intros observer Different;unfold out,mid;repeat rewrite SourceSchedulerQueueActorPaths.other by exact Different;reflexivity].
Qed.
Theorem complete hash base gate ds jobs s next:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.ReadCount next)->exists out result,
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(next result) /\ Others s out /\ SourceSchedulerReadFramedProgress.Stable V(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerQueueActorState.shared V out).
Proof.
 intros Valid Quiet At.
 destruct(start hash base gate ds jobs s next Valid Quiet At)as[begun[Prefix[Started[StartedQuiet[Pending[Waiting[StartOthers StartStable]]]]]]].
 destruct(SourceSchedulerQueueActorCountTicks.pending V hash base gate ds jobs begun who Started StartedQuiet Waiting)as[ready[result[Ticks[TickValid[TickQuiet[Reply[TickLocals TickStable]]]]]]].
 assert(ReadyAt:SourceSchedulerQueueActorState.actors V ready who=SourceSchedulerQueueActorState.Reading(SourceSchedulerCountReadCaller.Pending next))by(rewrite TickLocals;exact Pending).
 destruct(resume hash base gate ds jobs ready next result ReadyAt Reply)as[out[Suffix[OutAt[Same OutOthers]]]].
 assert(Run:SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s out).
 { eapply SourceSchedulerQueueActorPaths.append;[exact Prefix|eapply SourceSchedulerQueueActorPaths.append;[exact Ticks|exact Suffix]]. }
 destruct(SourceSchedulerQueueActorExecution.history V hash base gate ds jobs s out Run Valid Quiet)as[After[AfterQuiet Physical]].
 exists out,result;split;[exact Run|split;[exact After|split;[exact AfterQuiet|split;[exact OutAt|split]]]].
 - intros observer Different;rewrite OutOthers by exact Different;rewrite TickLocals;apply StartOthers;exact Different.
 - rewrite Same;eapply SourceSchedulerReadFramedProgress.stable_trans;[exact StartStable|exact TickStable].
Qed.
End Payload.
End SourceSchedulerQueueActorReadProgress.
Print Assumptions SourceSchedulerQueueActorReadProgress.complete.
