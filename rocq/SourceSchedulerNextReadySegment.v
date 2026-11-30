(** Composable finite execution segments retain both actual shared
    histories, literal source control, and eligibility for the next call.
    They do not assert termination, fairness, or a native primitive law. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerNextReadyIdle SourceSchedulerNextReadyCursor SourceSchedulerNextReadyPrelude
 SourceSchedulerNextReadyTrace SourceSchedulerNextReadyControl SourceSchedulerQueueActorState
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorAmbientCalls SourceSchedulerQueueActorAmbientProjection
 SourceSchedulerQueueActorReleaseEntry SourceSchedulerQueueActorCursorClaim SourceSchedulerQueueActorCursorEntry
 SourceSchedulerQueueActorCounterTicks SourceSchedulerLocalCursor SourceSchedulerQueueActorMutexProtocol SourceSchedulerMutex
 SourceSchedulerRoutedState SourceSchedulerRawDeferredExecution SourceDeferredCallerProgram
 SourceSchedulerStopReference SourceSchedulerStopProgress SourceTypedRefProtocol.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerNextReadySegment.
Module I:=SourceSchedulerNextReadyIdle.
Module C:=SourceSchedulerNextReadyCursor.
Module Prelude:=SourceSchedulerNextReadyPrelude.
Module N:=SourceSchedulerNextReadyControl.
Module T:=SourceSchedulerNextReadyTrace.
Module AS:=SourceSchedulerQueueActorState.
Module AM:=SourceSchedulerQueueActorAmbientExecution.
Module AC:=SourceSchedulerQueueActorAmbientCalls.
Module AP:=SourceSchedulerQueueActorAmbientProjection.
Module RE:=SourceSchedulerQueueActorReleaseEntry.
Module Claim:=SourceSchedulerQueueActorCursorClaim.
Module CE:=SourceSchedulerQueueActorCursorEntry.
Module CT:=SourceSchedulerQueueActorCounterTicks.
Module W:=SourceSchedulerLocalCursor.
Module MP:=SourceSchedulerQueueActorMutexProtocol.
Module M:=SourceSchedulerMutex.
Module R:=SourceSchedulerRoutedState.
Module RX:=SourceSchedulerRawDeferredExecution.
Module P:=SourceTypedRefProtocol.
Module Stop:=SourceSchedulerStopReference.
Module SP:=SourceSchedulerStopProgress.
Theorem stop_append s first mid second out:Stop.Runs s first mid->Stop.Runs mid second out->Stop.Runs s(first++second)out.
Proof. intro Run;induction Run;intro Tail;[exact Tail|eapply Stop.more;[exact H|apply IHRun;exact Tail]]. Qed.
Definition prelude_endpoint low high(popped:option(option nat)):=N.mkState low high(match popped with None=>N.Returned None|Some None=>N.Cursor|Some(Some key)=>N.Returned(Some key)end).
Lemma prelude_choice n low high stopped popped choice:Prelude.ControlPath n low high stopped popped choice->choice=prelude_endpoint low high popped.
Proof.
 intros[mid[First Last]];destruct popped as[[key|]|];destruct Last as[Flag Last];subst stopped;
 cbn[N.advance N.phase N.next N.lo N.hi]in First;injection First as Equal;subst mid.
 - cbn[N.advance N.phase N.next N.lo N.hi]in Last;injection Last as Equal;subst choice;reflexivity.
 - cbn[N.advance N.phase N.next N.lo N.hi]in Last;injection Last as Equal;subst choice;reflexivity.
 - subst choice;reflexivity.
Qed.
Section Payload.
Context(V:Type).
Record Eligible hash base gate ds jobs who(s:AS.State V)(stop:Stop.Ref):Prop:={
 valid:AM.Valid V hash base gate ds jobs s;
 counters:RE.Ready V who s;
 cursor:Claim.Available V who s;
 actor:exists answer,AS.actors V s who=AS.Ready(SourceDeferredCallerProgram.Return answer);
 stop_safe:Stop.Safe stop;
 stop_good:exists value,P.Good value stop;
 stop_available:SP.Available who stop
}.
Record Segment hash base gate ds jobs who(s out:AS.State V)(stop stopOut:Stop.Ref)(begin choice:N.State)(control:list N.Event)(events:list Stop.Event):Prop:={
 shared_run:RX.Runs V hash base gate ds jobs(AS.shared V s)(AS.shared V out);
 stop_run:Stop.Runs stop events stopOut;
 eligible:Eligible hash base gate ds jobs who out stopOut;
 unowned:M.owner(MP.mutex V(AS.shared V out))=None;
 block:W.blocks(CE.cursor V out)who=(N.lo choice,N.hi choice);
 source_run:T.Runs(length ds)begin control choice;
 buffers:R.buffers V(CT.routing V out)=R.buffers V(CT.routing V s)
}.
Definition Endpoint who choice out:=match N.phase choice with
 |N.Stop|N.Returned _=>AC.Free V who out
 |N.Sleeping=>MP.phase V who(AS.shared V out)=M.Sleeping
 |_=>False end.
Theorem append hash base gate ds jobs who s mid out stop stopMid stopOut begin middle choice control1 control2 events1 events2:
 Segment hash base gate ds jobs who s mid stop stopMid begin middle control1 events1->
 Segment hash base gate ds jobs who mid out stopMid stopOut middle choice control2 events2->
 Segment hash base gate ds jobs who s out stop stopOut begin choice(control1++control2)(events1++events2).
Proof.
 intros[Shared1 Stop1 Eligible1 Free1 Block1 Source1 Buffers1][Shared2 Stop2 Eligible2 Free2 Block2 Source2 Buffers2].
 constructor.
 - eapply AP.append;eassumption.
 - eapply stop_append;eassumption.
 - exact Eligible2.
 - exact Free2.
 - exact Block2.
 - eapply T.append;eassumption.
 - rewrite Buffers2;exact Buffers1.
Qed.
End Payload.
End SourceSchedulerNextReadySegment.
Print Assumptions SourceSchedulerNextReadySegment.append.
