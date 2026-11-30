(** One complete finite source iteration: actual stop get, optional
    deferred pop, local/fresh cursor and counter, and saturated idle path.
    It returns a record, reaches the recursive stop test, or suspends in
    a real condition wait. No wakeup or termination is manufactured. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerNextReadySegment SourceSchedulerNextReadyIdleTrace
 SourceSchedulerQueueActorPopFree SourceSchedulerQueueActorPopFrames SourceSchedulerQueueActorIdlePathFramed.
From ConLeche Require Import SourceSchedulerNextReadyRecordCursor SourceSchedulerQueueActorRecordReady.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerNextReadyRecordIteration.
Arguments SourceSchedulerNextReadySegment.eligible {V hash base gate ds jobs who s out stop stopOut begin choice control events} _.
Arguments SourceSchedulerNextReadySegment.block {V hash base gate ds jobs who s out stop stopOut begin choice control events} _.
Arguments SourceSchedulerNextReadySegment.unowned {V hash base gate ds jobs who s out stop stopOut begin choice control events} _.
Section Payload.
Context(V:Type).
Definition records s:=SourceSchedulerGlobalState.SourceSchedulerGlobalState.records V(SourceSchedulerNextReadySegment.CT.scheduler V s).
Theorem available who s out:records out=records s->SourceSchedulerQueueActorRecordReady.Ready V who s->SourceSchedulerQueueActorRecordReady.Ready V who out.
Proof. intros Frame Before;unfold SourceSchedulerQueueActorRecordReady.Ready;change(SourceSchedulerQueueActorRecordReady.ArrayReady V who(records out));rewrite Frame;exact Before. Qed.
Theorem prelude hash base gate ds jobs who s stop low high:
 SourceSchedulerNextReadySegment.Eligible V hash base gate ds jobs who s stop->SourceSchedulerNextReadySegment.AC.Free V who s->
 SourceSchedulerNextReadySegment.W.blocks(SourceSchedulerNextReadySegment.CE.cursor V s)who=(low,high)->SourceSchedulerNextReadySegment.M.owner(SourceSchedulerNextReadySegment.MP.mutex V(SourceSchedulerNextReadySegment.AS.shared V s))=None->
 exists out stopOut popped control events,
 SourceSchedulerNextReadySegment.Segment V hash base gate ds jobs who s out stop stopOut(SourceSchedulerNextReadySegment.N.mkState low high SourceSchedulerNextReadySegment.N.Stop)(SourceSchedulerNextReadySegment.prelude_endpoint low high popped)control events /\ SourceSchedulerNextReadySegment.AC.Free V who out /\ records out=records s.
Proof.
 intros[Valid Ready Available[answer At]Safe[value Good]StopAvailable]Free Block Unowned.
 destruct(SourceSchedulerNextReadySegment.Prelude.complete V hash base gate ds jobs s who answer low high stop value Valid At Free Unowned Good Safe StopAvailable)
 as[events[stopOut[stopped[popped[out[choice[StopRun[Reply[AfterStop[Last[Run[After[OutAt[OutFree[Frame[OutUnowned Source]]]]]]]]]]]]]]]].
 pose proof(SourceSchedulerNextReadySegment.prelude_choice(length ds)low high stopped popped choice Source)as Choice;subst choice.
 exists out,stopOut,popped,(SourceSchedulerNextReadySegment.N.ReadStop stopped::match popped with None=>[]|Some result=>[SourceSchedulerNextReadySegment.N.Popped result]end),events.
 split;[constructor|split;[exact OutFree|unfold records,SourceSchedulerNextReadySegment.CT.scheduler,SourceSchedulerNextReadySegment.CT.routing;rewrite(proj1 Frame);reflexivity]].
 - eapply SourceSchedulerNextReadySegment.AP.history;eassumption.
 - exact StopRun.
 - constructor.
   + exact After.
   + eapply SourceSchedulerQueueActorPopFree.counter_ready;eassumption.
   + eapply SourceSchedulerQueueActorPopFree.cursor_ready;eassumption.
   + eexists;exact OutAt.
   + exact AfterStop.
   + exact Last.
   + right;eexists;exact Reply.
 - exact OutUnowned.
 - eapply SourceSchedulerNextReadySegment.I.block_frame;eassumption.
 - apply SourceSchedulerNextReadySegment.T.prelude;exact Source.
 - exact(proj1(proj2 Frame)).
Qed.
Theorem cursor hash base gate ds jobs who s stop low high:
 SourceSchedulerNextReadySegment.Eligible V hash base gate ds jobs who s stop->SourceSchedulerNextReadySegment.AC.Free V who s->
 SourceSchedulerNextReadySegment.W.blocks(SourceSchedulerNextReadySegment.CE.cursor V s)who=(low,high)->SourceSchedulerNextReadySegment.M.owner(SourceSchedulerNextReadySegment.MP.mutex V(SourceSchedulerNextReadySegment.AS.shared V s))=None->
 exists out choice control,
 SourceSchedulerNextReadySegment.Segment V hash base gate ds jobs who s out stop stop(SourceSchedulerNextReadySegment.N.mkState low high SourceSchedulerNextReadySegment.N.Cursor)choice control[] /\ SourceSchedulerNextReadyRecordCursor.Outcome(length ds)choice /\ SourceSchedulerNextReadySegment.AC.Free V who out /\ SourceSchedulerNextReadyRecordCursor.ReadyOutcome choice(SourceSchedulerNextReadySegment.CT.receipts V out) /\ records out=records s.
Proof.
 intros[Valid Ready Available[answer At]Safe Good StopAvailable]Free Block Unowned.
 destruct(SourceSchedulerNextReadyRecordCursor.complete V hash base gate ds jobs s who answer low high Valid Ready Available At Free Block Unowned)
 as[out[control[choice[Run[After[OutReady[OutAvailable[OutAt[OutFree[OutUnowned[OutBlock[Source[Outcome[Physical[Buffers [Receipt Records]]]]]]]]]]]]]]]].
 exists out,choice,control;split.
 - constructor.
   + eapply SourceSchedulerNextReadySegment.AP.history;eassumption.
   + constructor.
   + constructor;[exact After|exact OutReady|exact OutAvailable|eexists;exact OutAt|exact Safe|exact Good|exact StopAvailable].
   + exact OutUnowned.
   + exact OutBlock.
   + exact Source.
   + exact Buffers.
 - split;[exact Outcome|split;[exact OutFree|split;assumption]].
Qed.
Theorem idle hash base gate ds jobs who s stop low high:
 SourceSchedulerNextReadySegment.Eligible V hash base gate ds jobs who s stop->SourceSchedulerNextReadySegment.AC.Free V who s->
 SourceSchedulerNextReadySegment.W.blocks(SourceSchedulerNextReadySegment.CE.cursor V s)who=(low,high)->SourceSchedulerNextReadySegment.M.owner(SourceSchedulerNextReadySegment.MP.mutex V(SourceSchedulerNextReadySegment.AS.shared V s))=None->
 exists out stopOut choice control events,
 SourceSchedulerNextReadySegment.Segment V hash base gate ds jobs who s out stop stopOut(SourceSchedulerNextReadySegment.N.mkState low high SourceSchedulerNextReadySegment.N.Request)choice control events /\ SourceSchedulerNextReadySegment.Endpoint V who choice out /\ records out=records s.
Proof.
 intros[Valid Ready Available[answer At]Safe[value Good]StopAvailable]Free Block Unowned.
 destruct(SourceSchedulerNextReadySegment.I.complete V hash base gate ds jobs s who answer low high stop value Valid Ready Available At Free Block Unowned Good Safe StopAvailable)
 as[out[stopOut[events[stopped[count[Physical[StopRun[Reply[AfterStop[Last[After[OutReady[OutAvailable[OutAt[Phase[OutUnowned[OutBlock[Source Frame]]]]]]]]]]]]]]]]]].
 exists out,stopOut,(SourceSchedulerNextReadyIdleTrace.endpoint low high count),(SourceSchedulerNextReadyIdleTrace.events stopped count),events;split.
 - constructor.
   + exact Physical.
   + exact StopRun.
   + constructor;[exact After|exact OutReady|exact OutAvailable|eexists;exact OutAt|exact AfterStop|exact Last|right;eexists;exact Reply].
   + exact OutUnowned.
   + exact OutBlock.
   + exact Source.
   + exact(proj1(proj2 Frame)).
 - split;[unfold SourceSchedulerNextReadySegment.Endpoint,SourceSchedulerNextReadyIdleTrace.endpoint;cbn[SourceSchedulerNextReadySegment.N.phase];destruct(SourceSchedulerQueueActorIdlePathFramed.sleeping count);exact Phase|unfold records,SourceSchedulerNextReadySegment.CT.scheduler,SourceSchedulerNextReadySegment.CT.routing;rewrite(proj1 Frame);reflexivity].
Qed.
Theorem complete hash base gate ds jobs who s stop low high:
 SourceSchedulerNextReadySegment.Eligible V hash base gate ds jobs who s stop->SourceSchedulerNextReadySegment.AC.Free V who s->
 SourceSchedulerNextReadySegment.W.blocks(SourceSchedulerNextReadySegment.CE.cursor V s)who=(low,high)->SourceSchedulerNextReadySegment.M.owner(SourceSchedulerNextReadySegment.MP.mutex V(SourceSchedulerNextReadySegment.AS.shared V s))=None->
 exists out stopOut choice control events,
 SourceSchedulerNextReadySegment.Segment V hash base gate ds jobs who s out stop stopOut(SourceSchedulerNextReadySegment.N.mkState low high SourceSchedulerNextReadySegment.N.Stop)choice control events /\ SourceSchedulerNextReadySegment.Endpoint V who choice out /\ records out=records s.
Proof.
 intros Eligible Free Block Unowned.
 destruct(prelude hash base gate ds jobs who s stop low high Eligible Free Block Unowned)
 as[mid[stopMid[popped[first[events1[First [MidFree Records1]]]]]]].
 destruct popped as[[key|]|].
 - exists mid,stopMid,(SourceSchedulerNextReadySegment.prelude_endpoint low high(Some(Some key))),first,events1;split;[exact First|split;assumption].
 - destruct(cursor hash base gate ds jobs who mid stopMid low high
     (SourceSchedulerNextReadySegment.eligible First)MidFree(SourceSchedulerNextReadySegment.block First)(SourceSchedulerNextReadySegment.unowned First))
   as[after[choice[second[Second[Allowed[AfterFree [Receipt Records2]]]]]]].
   assert(Joined:SourceSchedulerNextReadySegment.Segment V hash base gate ds jobs who s after stop stopMid(SourceSchedulerNextReadySegment.N.mkState low high SourceSchedulerNextReadySegment.N.Stop)choice(first++second)(events1++[]))by(eapply SourceSchedulerNextReadySegment.append;[exact First|exact Second]).
   assert(RecordsJoined:records after=records s)by(rewrite Records2;exact Records1).
   destruct choice as[cl ch phase];destruct phase;cbn[SourceSchedulerNextReadyRecordCursor.Outcome SourceSchedulerNextReadySegment.N.phase]in Allowed;try contradiction.
   + exists after,stopMid,(SourceSchedulerNextReadySegment.N.mkState cl ch SourceSchedulerNextReadySegment.N.Stop),(first++second),(events1++[]);split;[exact Joined|split;[exact AfterFree|exact RecordsJoined]].
   + destruct(idle hash base gate ds jobs who after stopMid cl ch
       (SourceSchedulerNextReadySegment.eligible Joined)AfterFree(SourceSchedulerNextReadySegment.block Joined)(SourceSchedulerNextReadySegment.unowned Joined))
     as[out[stopOut[choice[third[events3[Third [End Records3]]]]]]].
     exists out,stopOut,choice,((first++second)++third),((events1++[])++events3);split;[eapply SourceSchedulerNextReadySegment.append;[exact Joined|exact Third]|split;[exact End|rewrite Records3;exact RecordsJoined]].
   + exists after,stopMid,(SourceSchedulerNextReadySegment.N.mkState cl ch(SourceSchedulerNextReadySegment.N.Returned answer)),(first++second),(events1++[]);split;[exact Joined|split;[exact AfterFree|exact RecordsJoined]].
 - exists mid,stopMid,(SourceSchedulerNextReadySegment.prelude_endpoint low high None),first,events1;split;[exact First|split;assumption].
Qed.
End Payload.
End SourceSchedulerNextReadyRecordIteration.
Print Assumptions SourceSchedulerNextReadyRecordIteration.complete.
