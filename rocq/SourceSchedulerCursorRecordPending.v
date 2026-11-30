(** A pending cursor claim completes through real overlapping reference
    ticks and returns the actual old cursor. Its new block is exactly
    (old, min n (old+64)), including old=n at saturation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefModifyAcquisition SourceTypedRefModifyProgress
 SourceSchedulerLocalCursor SourceSchedulerCursorCalls SourceSchedulerBlockOwnership
 SourceSchedulerQueueActorCursorEntry SourceSchedulerCursorRecordTicks
 SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution SourceSchedulerQueueActorPaths.
Unset Implicit Arguments.
Module SourceSchedulerCursorRecordPending.
Module P:=SourceTypedRefProtocol.
Module W:=SourceSchedulerLocalCursor.
Module C:=SourceSchedulerCursorCalls.
Module CE:=SourceSchedulerQueueActorCursorEntry.
Module T:=SourceSchedulerCursorRecordTicks.
Module AS:=SourceSchedulerQueueActorState.
Module AX:=SourceSchedulerQueueActorExecution.
Section Payload.
Context(V:Type).
Theorem complete hash base gate ds jobs s who:
 AS.Valid V hash base gate ds jobs s->AS.Quiet V s->
 P.threads(T.reference V s)who=P.WaitingModify(C.claim(length ds))->exists out actual,
 AX.Runs V hash base gate ds jobs s out /\ AS.Valid V hash base gate ds jobs out /\ AS.Quiet V out /\
 P.threads(T.reference V out)who=P.Returned(inr actual) /\
 W.blocks(CE.cursor V out)who=(actual,C.next(length ds)actual) /\ actual<=length ds /\ T.Stable V s out /\ T.records V out=T.records V s.
Proof.
 intros Valid Quiet Waiting.
 destruct(CE.global V hash base gate ds jobs s Valid)as[Publications[[frontier[Good[Safe[Bound Own]]]]Rest]].
 destruct(SourceTypedRefModifyAcquisition.available nat nat(T.reference V s)who(C.claim(length ds))frontier Good Waiting)
 as[prefix[raw[actual[Prefix[Length[Cell Pending]]]]]].
 destruct(T.history V hash base gate ds jobs _ _ _ Prefix s eq_refl)as[mid[Before[MidRef [Frame1 Records1]]]].
 destruct(AX.history V hash base gate ds jobs s mid Before Valid Quiet)as[MidValid[MidQuiet Physical]].
 destruct(CE.global V hash base gate ds jobs mid MidValid)as[Publications2[[current[Current[Safe2[Bound2 Own2]]]]Rest2]].
 assert(ActualBound:actual<=length ds).
 { change(P.Good current(T.reference V mid))in Current;unfold P.Good in Current;rewrite MidRef,Cell in Current.
   destruct Current as[Equal Empty];subst current;exact Bound2. }
 destruct(SourceTypedRefModifyProgress.ticks nat nat raw who(C.claim(length ds))actual Cell Pending)
 as[first[last[Acquire[Release Reply]]]].
 assert(First:P.tick who(T.reference V mid)=Some(first,P.Silent))by(rewrite MidRef;exact Acquire).
 destruct(T.tick V hash base gate ds jobs mid who first P.Silent First)as[held[One[Held [Frame2 Records2]]]].
 assert(HeldRef:T.reference V held=first)by(unfold T.reference;rewrite Held;reflexivity).
 assert(Second:P.tick who(T.reference V held)=Some(last,P.Modify who actual actual(C.next(length ds)actual)))by(rewrite HeldRef;exact Release).
 destruct(T.tick V hash base gate ds jobs held who last(P.Modify who actual actual(C.next(length ds)actual))Second)as[out[Two[Final [Frame3 Records3]]]].
 assert(Execution:AX.Runs V hash base gate ds jobs s out).
 { eapply SourceSchedulerQueueActorPaths.append;[exact Before|eapply AX.more;[exact One|eapply AX.more;[exact Two|constructor]]]. }
 destruct(AX.history V hash base gate ds jobs s out Execution Valid Quiet)as[After[Ready Raw]].
 exists out,actual;split;[exact Execution|split;[exact After|split;[exact Ready|split]]].
 - unfold T.reference;rewrite Final;exact Reply.
 - split;[rewrite Final;cbn[W.ticked W.blocks];apply SourceSchedulerBlockOwnership.same|split;[exact ActualBound|]].
   split;[eapply T.stable_trans;[exact Frame1|eapply T.stable_trans;[exact Frame2|exact Frame3]]|rewrite Records3,Records2;exact Records1].
Qed.
End Payload.
End SourceSchedulerCursorRecordPending.
Print Assumptions SourceSchedulerCursorRecordPending.complete.
