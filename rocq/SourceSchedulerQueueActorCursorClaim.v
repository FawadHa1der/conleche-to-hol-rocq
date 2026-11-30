(** A complete fresh cursor claim includes its actual invocation and all
    take/put steps. Caller availability is restored, and the returned old
    cursor and new block are obtained from the executed callback. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefThreadFrames
 SourceSchedulerLocalCursor SourceSchedulerCursorCalls SourceSchedulerQueueActorCursorEntry
 SourceSchedulerQueueActorCursorTicks SourceSchedulerQueueActorCursorPending
 SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorCursorClaim.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module W:=SourceSchedulerLocalCursor.
Module C:=SourceSchedulerCursorCalls.
Module CE:=SourceSchedulerQueueActorCursorEntry.
Module T:=SourceSchedulerQueueActorCursorTicks.
Module AS:=SourceSchedulerQueueActorState.
Module AX:=SourceSchedulerQueueActorExecution.
Section Payload.
Context(V:Type).
Definition Available who s:=P.threads(T.reference V s)who=P.Idle \/ exists answer,P.threads(T.reference V s)who=P.Returned answer.
Theorem invoke s who n:Available who s->exists raw,
 H.invoke nat nat who(H.ModifyGet(C.claim n))(T.reference V s)=Some raw /\
 P.threads raw who=P.WaitingModify(C.claim n).
Proof.
 intro Ready;set(raw:=P.update(T.reference V s)who(P.WaitingModify(C.claim n))).
 assert(Call:H.invoke nat nat who(H.ModifyGet(C.claim n))(T.reference V s)=Some raw).
 { unfold H.invoke;destruct Ready as[Idle|[answer Returned]];[rewrite Idle|rewrite Returned];reflexivity. }
 exists raw;split;[exact Call|exact(SourceTypedRefThreadFrames.invoke_owner nat nat _ _ _ _ Call)].
Qed.
Theorem complete hash base gate ds jobs s who:
 AS.Valid V hash base gate ds jobs s->AS.Quiet V s->Available who s->exists out actual,
 AX.Runs V hash base gate ds jobs s out /\ AS.Valid V hash base gate ds jobs out /\ AS.Quiet V out /\
 Available who out /\ P.threads(T.reference V out)who=P.Returned(inr actual) /\
 W.blocks(CE.cursor V out)who=(actual,C.next(length ds)actual) /\ actual<=length ds /\ T.Stable V s out.
Proof.
 intros Valid Quiet Ready;destruct(invoke s who(length ds)Ready)as[raw[Call Waiting]].
 destruct(T.call V hash base gate ds jobs s who raw Call)as[mid[One[Cursor Frame1]]].
 destruct(AX.one V hash base gate ds jobs s mid One Valid Quiet)as[MidValid[MidQuiet Physical]].
 assert(Pending:P.threads(T.reference V mid)who=P.WaitingModify(C.claim(length ds)))by(unfold T.reference;rewrite Cursor;exact Waiting).
 destruct(SourceSchedulerQueueActorCursorPending.complete V hash base gate ds jobs mid who MidValid MidQuiet Pending)
 as[out[actual[Run[After[OutQuiet[Reply[Block[Bound Frame2]]]]]]]].
 exists out,actual;split;[eapply AX.more;[exact One|exact Run]|split;[exact After|split;[exact OutQuiet|split]]].
 - right;eexists;exact Reply.
 - split;[exact Reply|split;[exact Block|split;[exact Bound|eapply T.stable_trans;eassumption]]].
Qed.
End Payload.
End SourceSchedulerQueueActorCursorClaim.
Print Assumptions SourceSchedulerQueueActorCursorClaim.complete.
