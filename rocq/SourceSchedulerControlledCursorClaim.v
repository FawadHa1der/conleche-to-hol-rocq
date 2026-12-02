(** A literal cursor.modifyGet call, with every physical cursor tick
    retained. The old cursor, local block and record-preserving runtime
    history follow from the actual invocation and callback release. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory
 SourceTypedRefModifyCall SourceTypedRefGetCall SourceSchedulerLocalCursor
 SourceSchedulerCursorCalls SourceSchedulerControlledCursorTicks
 SourceSchedulerControlledCursorTail SourceSchedulerCursorRecordTicks
 SourceSchedulerQueueActorCursorEntry SourceSchedulerQueueActorState
 SourceSchedulerQueueActorExecution SourceSchedulerQueueActorRouting
 SourceSchedulerGlobalSteps SourceSchedulerRecordTrace.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerControlledCursorClaim.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module W:=SourceSchedulerLocalCursor.
Module C:=SourceSchedulerCursorCalls.
Module T:=SourceSchedulerCursorRecordTicks.
Module Q:=SourceSchedulerControlledCursorTicks.
Module CE:=SourceSchedulerQueueActorCursorEntry.
Module AS:=SourceSchedulerQueueActorState.
Module AX:=SourceSchedulerQueueActorExecution.
Section Payload.
Context(V:Type).
Definition entry s raw:=T.move V s(W.invoked(CE.cursor V s)raw).
Definition Call n who before after actual:=exists raw events,
 H.invoke nat nat who(H.ModifyGet(C.claim n))(T.reference V before)=Some raw /\
 Q.Runs V(entry before raw)events after /\
 P.threads(T.reference V after)who=P.Returned(inr actual) /\
 exists prefix,events=prefix++[(who,P.Silent);(who,P.Modify who actual actual(C.next n actual))].
Theorem enter hash base gate ds jobs s who raw:
 H.invoke nat nat who(H.ModifyGet(C.claim(length ds)))(T.reference V s)=Some raw->
 AX.Step V hash base gate ds jobs s(entry s raw).
Proof.
 intro Invoke;apply AX.routing;apply SourceSchedulerQueueActorRouting.scheduler;
 eapply SourceSchedulerGlobalSteps.cursor_call;exact Invoke.
Qed.
Theorem actual hash base gate ds jobs who before after value:
 Call(length ds)who before after value->SourceSchedulerRecordTrace.Primitive V hash base gate ds jobs before after.
Proof.
 intros(raw & events & Invoke & Ticks & Reply & Prefix).
 eapply SourceSchedulerRecordTrace.primitive_more;[eapply enter;exact Invoke|reflexivity|].
 exact(Q.actual V hash base gate ds jobs _ _ _ Ticks).
Qed.
Theorem frame n who before after value:Call n who before after value->
 T.Stable V before after /\ T.records V after=T.records V before.
Proof.
 intros(raw & events & Invoke & Ticks & Reply & Prefix).
 destruct(T.moved V before(W.invoked(CE.cursor V before)raw))as[Cursor[First Records]].
 destruct(Q.frame V _ _ _ Ticks)as[Last Final];split;[eapply T.stable_trans;eassumption|rewrite Final;exact Records].
Qed.
Theorem bounds hash base gate ds jobs who before after value:
 AS.Valid V hash base gate ds jobs before->AS.Quiet V before->Call(length ds)who before after value->
 value<=length ds /\ W.blocks(CE.cursor V after)who=(value,C.next(length ds)value).
Proof.
 intros Valid Quiet(raw & events & Invoke & Ticks & Reply & prefix & Events).
 destruct(AX.one V hash base gate ds jobs before(entry before raw)(enter hash base gate ds jobs before who raw Invoke)Valid Quiet)
  as[MidValid[MidQuiet Physical]].
 rewrite Events in Ticks.
 replace(prefix++[(who,P.Silent);(who,P.Modify who value value(C.next(length ds)value))])
  with((prefix++[(who,P.Silent)])++[(who,P.Modify who value value(C.next(length ds)value))])in Ticks
  by(rewrite<-app_assoc;reflexivity).
 exact(SourceSchedulerControlledCursorTail.bounds V hash base gate ds jobs _ _ who value after MidValid MidQuiet Ticks).
Qed.
Theorem complete hash base gate ds jobs who before:
 AS.Valid V hash base gate ds jobs before->AS.Quiet V before->
 SourceTypedRefGetCall.Available nat nat who(T.reference V before)->
 exists after value,Call(length ds)who before after value /\
 SourceTypedRefGetCall.Available nat nat who(T.reference V after).
Proof.
 intros Valid Quiet Available.
 destruct(CE.global V hash base gate ds jobs before Valid)as[Publications[[frontier[Good[Safe[Bound Own]]]]Rest]].
 destruct(SourceTypedRefModifyCall.complete nat nat who(C.claim(length ds))(T.reference V before)frontier Good Available)
  as[events[final[value[Executed[Length[Ready FinalGood]]]]]].
 destruct Executed as(raw & Invoke & RawTicks & Cell & Reply & prefix & Events).
 assert(Initial:T.reference V(entry before raw)=raw)by(unfold T.reference,entry;rewrite(proj1(T.moved V before(W.invoked(CE.cursor V before)raw)));reflexivity).
 destruct(Q.complete V _ _ _ RawTicks(entry before raw)Initial)as[after[Ticks Ref]].
 exists after,value;split.
 - exists raw,events;split;[exact Invoke|split;[exact Ticks|split;[rewrite Ref;exact Reply|exists prefix;exact Events]]].
 - rewrite Ref;exact Ready.
Qed.
End Payload.
End SourceSchedulerControlledCursorClaim.
Print Assumptions SourceSchedulerControlledCursorClaim.actual.
Print Assumptions SourceSchedulerControlledCursorClaim.bounds.
Print Assumptions SourceSchedulerControlledCursorClaim.complete.
