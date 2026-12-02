(** The final physical claim release determines the new local block.
    The pre-release cursor invariant bounds the returned old cursor. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceTypedRefProtocol SourceSchedulerLocalCursor
 SourceSchedulerCursorCalls SourceSchedulerBlockOwnership
 SourceSchedulerControlledCursorTicks SourceSchedulerCursorRecordTicks
 SourceSchedulerQueueActorCursorEntry SourceSchedulerQueueActorState
 SourceSchedulerQueueActorExecution SourceSchedulerRecordTrace.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerControlledCursorTail.
Module P:=SourceTypedRefProtocol.
Module W:=SourceSchedulerLocalCursor.
Module C:=SourceSchedulerCursorCalls.
Module T:=SourceSchedulerCursorRecordTicks.
Module Q:=SourceSchedulerControlledCursorTicks.
Module CE:=SourceSchedulerQueueActorCursorEntry.
Module AS:=SourceSchedulerQueueActorState.
Module AX:=SourceSchedulerQueueActorExecution.
Section Payload.
Context(V:Type).
Theorem split s prefix tail out:Q.Runs V s(prefix++tail)out->
 exists mid,Q.Runs V s prefix mid /\ Q.Runs V mid tail out.
Proof.
 revert s;induction prefix as[|[who event]prefix IH];intros s Run.
 - exists s;split;[constructor|exact Run].
 - cbn in Run;inversion Run as[|start caller raw ev events final First Rest];subst.
   destruct(IH _ Rest)as[mid[Before After]];exists mid;split;[eapply Q.more;[exact First|exact Before]|exact After].
Qed.
Theorem last s who old answer value out:
 Q.Runs V s[(who,P.Modify who old answer value)]out->
 W.blocks(CE.cursor V out)who=(answer,value) /\
 exists raw,P.tick who(T.reference V s)=Some(raw,P.Modify who old answer value).
Proof.
 intro Run;inversion Run as[|start caller raw ev events final First Rest];subst.
 inversion Rest;subst;split.
 - rewrite(proj1(T.moved V s(W.ticked(CE.cursor V s)raw(P.Modify who old answer value))));
   cbn[W.ticked W.blocks];apply SourceSchedulerBlockOwnership.same.
 - exists raw;exact First.
Qed.
Theorem bounds hash base gate ds jobs s prefix who actual out:
 AS.Valid V hash base gate ds jobs s->AS.Quiet V s->
 Q.Runs V s(prefix++[(who,P.Modify who actual actual(C.next(length ds)actual))])out->
 actual<=length ds /\ W.blocks(CE.cursor V out)who=(actual,C.next(length ds)actual).
Proof.
 intros Valid Quiet Run;destruct(split s prefix _ out Run)as[mid[Before Last]].
 destruct(last mid who actual actual(C.next(length ds)actual)out Last)as[Block[raw Tick]].
 pose proof(SourceSchedulerRecordTrace.primitive_actual V hash base gate ds jobs _ _
  (Q.actual V hash base gate ds jobs _ _ _ Before))as Execution.
 destruct(AX.history V hash base gate ds jobs s mid Execution Valid Quiet)as[MidValid[MidQuiet Raw]].
 destruct(CE.global V hash base gate ds jobs mid MidValid)as[Publications[[frontier[Good[Safe[Bound Own]]]]Rest]].
 destruct(P.refinement nat nat frontier(T.reference V mid)who raw
  (P.Modify who actual actual(C.next(length ds)actual))Good Tick)as[next[Observed Next]].
 destruct Observed as[Equal NextValue];split;[rewrite Equal;exact Bound|exact Block].
Qed.
End Payload.
End SourceSchedulerControlledCursorTail.
Print Assumptions SourceSchedulerControlledCursorTail.bounds.
