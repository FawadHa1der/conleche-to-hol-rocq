(** Consume the selected local cursor entry and perform its actual
    decrement. Invocation, counter ticks and reply delivery are explicit;
    the runtime trace is derived from those operations. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceTypedRefProtocol SourceSchedulerLocalCursor
 SourceSchedulerCounterCells SourceSchedulerCounterArrayCalls SourceSchedulerCounterTickProgress
 SourceSchedulerControlledCounterTicks SourceSchedulerQueueActorCounterTicks
 SourceSchedulerQueueActorReleaseEntry SourceSchedulerQueueActorState
 SourceSchedulerQueueActorExecution SourceSchedulerQueueActorRouting
 SourceSchedulerCursorRecordEntry SourceSchedulerReachableCounter
 SourceSchedulerGlobalState SourceSchedulerGlobalSteps SourceSchedulerRecordTrace.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerControlledCursorConsume.
Module P:=SourceTypedRefProtocol.
Module W:=SourceSchedulerLocalCursor.
Module C:=SourceSchedulerCounterCells.
Module Q:=SourceSchedulerControlledCounterTicks.
Module CT:=SourceSchedulerQueueActorCounterTicks.
Module RE:=SourceSchedulerQueueActorReleaseEntry.
Module CE:=SourceSchedulerCursorRecordEntry.
Module AS:=SourceSchedulerQueueActorState.
Module AX:=SourceSchedulerQueueActorExecution.
Module G:=SourceSchedulerGlobalState.
Module GS:=SourceSchedulerGlobalSteps.
Section Payload.
Context(V:Type).
Definition entry before local key cell:=CT.advanced V before(Some(key,P.Silent))None
 (GS.walked V(GS.replaced V(CT.scheduler V before)key cell)local)None.
Definition delivered before key cell index ready:=CT.advanced V before None(Some(key,(index,ready)))
 (GS.replaced V(CT.scheduler V before)key cell)None.
Definition Call who key before after ready:=exists local cell requested middle events returned final index,
 W.consume who(CE.cursor V before)=Some(local,key) /\
 nth_error(G.counts V(CT.scheduler V before))key=Some cell /\
 C.request who(Some key)cell=Some requested /\
 Q.Runs V key(entry before local key requested)events middle /\
 nth_error(G.counts V(CT.scheduler V middle))key=Some returned /\
 C.deliver who returned=Some(final,(index,ready)) /\
 after=delivered middle key final index ready.
Theorem enter hash base gate ds jobs who before local key cell requested:
 W.consume who(CE.cursor V before)=Some(local,key)->
 nth_error(G.counts V(CT.scheduler V before))key=Some cell->
 C.request who(Some key)cell=Some requested->
 AX.Step V hash base gate ds jobs before(entry before local key requested).
Proof.
 intros Take At Request;apply AX.routing;apply SourceSchedulerQueueActorRouting.scheduler;
 eapply GS.cursor_take;[exact Take|exact At|exact Request].
Qed.
Theorem receive hash base gate ds jobs who before key cell final index ready:
 nth_error(G.counts V(CT.scheduler V before))key=Some cell->
 C.deliver who cell=Some(final,(index,ready))->
 AX.Step V hash base gate ds jobs before(delivered before key final index ready).
Proof.
 intros At Reply;apply AX.routing;apply SourceSchedulerQueueActorRouting.scheduler;
 eapply GS.count_receive;[exact At|exact Reply].
Qed.
Theorem actual hash base gate ds jobs who key before after ready:Call who key before after ready->
 SourceSchedulerRecordTrace.Primitive V hash base gate ds jobs before after.
Proof.
 intros(local & cell & requested & middle & events & returned & final & index & Take & At & Request & Ticks & Last & Reply & After).
 subst after;eapply SourceSchedulerRecordTrace.primitive_more.
 - eapply enter;[exact Take|exact At|exact Request].
 - reflexivity.
 - eapply SourceSchedulerRecordTrace.primitive_append.
   + exact(Q.actual V hash base gate ds jobs _ _ _ _ Ticks).
   + eapply SourceSchedulerRecordTrace.primitive_more;[eapply receive;[exact Last|exact Reply]|reflexivity|constructor].
Qed.
Theorem complete hash base gate ds jobs who before local key:
 AS.Valid V hash base gate ds jobs before->AS.Quiet V before->RE.Ready V who before->
 W.consume who(CE.cursor V before)=Some(local,key)->
 exists after actual,Call who key before after((actual-1)=?0).
Proof.
 intros Valid Quiet Available Take.
 destruct(CE.global V hash base gate ds jobs before Valid)as[Publications[Cursor[Cells Size]]].
 destruct(W.taken(length ds)(CE.cursor V before)who local key Cursor Take)as[Local[Inside[Fresh Used]]].
 assert(Bound:key<length(G.counts V(CT.scheduler V before)))by(rewrite Size;exact Inside).
 destruct(nth_error(G.counts V(CT.scheduler V before))key)as[cell|]eqn:At.
 2:{ apply nth_error_Some in Bound;contradiction. }
 pose proof(SourceSchedulerCounterArrayCalls.member _ _ _ Cells At)as CellValid.
 destruct(RE.request who key cell CellValid(Available key cell At))as[requested[Request Waiting]].
 set(start:=entry before local key requested).
 assert(First:AX.Step V hash base gate ds jobs before start)by(eapply enter;[exact Take|exact At|exact Request]).
 destruct(AX.one V hash base gate ds jobs before start First Valid Quiet)as[StartValid[StartQuiet Physical]].
 assert(StartAt:nth_error(G.counts V(CT.scheduler V start))key=Some requested).
 { unfold start,entry;eapply SourceSchedulerCounterArrayCalls.same;exact At. }
 pose proof(proj1(proj1(AS.shared_valid V hash base gate ds jobs start StartValid)))as History.
 destruct(SourceSchedulerReachableCounter.good V hash base gate ds jobs _ _ _ key requested History StartAt)
  as[RequestedValid[value Good]].
 destruct(SourceSchedulerCounterTickProgress.pending requested who value RequestedValid Good Waiting)
  as[prefix[actual[index[final[[returned[Ticks Reply]][Length[FinalValid Returned]]]]]]].
 destruct(Q.complete V _ _ _ Ticks start key StartAt)as[middle[Run Last]].
 exists(delivered middle key final index((actual-1)=?0)),actual.
 exists local,cell,requested,middle,(prefix++[(who,P.Silent);(who,P.Modify who actual(actual-1)(actual-1))]),returned,final,index.
 split;[exact Take|split;[exact At|split;[exact Request|split;[exact Run|split;[exact Last|split;[exact Reply|reflexivity]]]]]].
Qed.
End Payload.
End SourceSchedulerControlledCursorConsume.
Print Assumptions SourceSchedulerControlledCursorConsume.actual.
Print Assumptions SourceSchedulerControlledCursorConsume.complete.
