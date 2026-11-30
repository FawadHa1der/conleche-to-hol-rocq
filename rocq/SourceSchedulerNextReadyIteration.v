(** One complete finite source iteration: actual stop get, optional
    deferred pop, local/fresh cursor and counter, and saturated idle path.
    It returns a record, reaches the recursive stop test, or suspends in
    a real condition wait. No wakeup or termination is manufactured. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerNextReadySegment SourceSchedulerNextReadyIdleTrace
 SourceSchedulerQueueActorPopFree SourceSchedulerQueueActorPopFrames SourceSchedulerQueueActorIdlePathFramed.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerNextReadyIteration.
Module S:=SourceSchedulerNextReadySegment.
Module N:=S.N.
Module T:=S.T.
Module AS:=S.AS.
Module AM:=S.AM.
Module AC:=S.AC.
Module AP:=S.AP.
Module P:=S.P.
Module MP:=S.MP.
Module M:=S.M.
Module W:=S.W.
Module CE:=S.CE.
Module CT:=S.CT.
Module R:=S.R.
Module C:=S.C.
Module I:=S.I.
Module Prelude:=S.Prelude.
Module Pop:=SourceSchedulerQueueActorPopFree.
Module IT:=SourceSchedulerNextReadyIdleTrace.
Module IP:=SourceSchedulerQueueActorIdlePathFramed.
Arguments S.eligible {V hash base gate ds jobs who s out stop stopOut begin choice control events} _.
Arguments S.block {V hash base gate ds jobs who s out stop stopOut begin choice control events} _.
Arguments S.unowned {V hash base gate ds jobs who s out stop stopOut begin choice control events} _.
Section Payload.
Context(V:Type).
Theorem prelude hash base gate ds jobs who s stop low high:
 S.Eligible V hash base gate ds jobs who s stop->AC.Free V who s->
 W.blocks(CE.cursor V s)who=(low,high)->M.owner(MP.mutex V(AS.shared V s))=None->
 exists out stopOut popped control events,
 S.Segment V hash base gate ds jobs who s out stop stopOut(N.mkState low high N.Stop)(S.prelude_endpoint low high popped)control events /\ AC.Free V who out.
Proof.
 intros[Valid Ready Available[answer At]Safe[value Good]StopAvailable]Free Block Unowned.
 destruct(Prelude.complete V hash base gate ds jobs s who answer low high stop value Valid At Free Unowned Good Safe StopAvailable)
 as[events[stopOut[stopped[popped[out[choice[StopRun[Reply[AfterStop[Last[Run[After[OutAt[OutFree[Frame[OutUnowned Source]]]]]]]]]]]]]]]].
 pose proof(S.prelude_choice(length ds)low high stopped popped choice Source)as Choice;subst choice.
 exists out,stopOut,popped,(N.ReadStop stopped::match popped with None=>[]|Some result=>[N.Popped result]end),events.
 split;[constructor|exact OutFree].
 - eapply AP.history;eassumption.
 - exact StopRun.
 - constructor.
   + exact After.
   + eapply Pop.counter_ready;eassumption.
   + eapply Pop.cursor_ready;eassumption.
   + eexists;exact OutAt.
   + exact AfterStop.
   + exact Last.
   + right;eexists;exact Reply.
 - exact OutUnowned.
 - eapply I.block_frame;eassumption.
 - apply T.prelude;exact Source.
 - exact(proj1(proj2 Frame)).
Qed.
Theorem cursor hash base gate ds jobs who s stop low high:
 S.Eligible V hash base gate ds jobs who s stop->AC.Free V who s->
 W.blocks(CE.cursor V s)who=(low,high)->M.owner(MP.mutex V(AS.shared V s))=None->
 exists out choice control,
 S.Segment V hash base gate ds jobs who s out stop stop(N.mkState low high N.Cursor)choice control[] /\ C.Outcome(length ds)choice /\ AC.Free V who out /\ C.ReadyOutcome choice(CT.receipts V out).
Proof.
 intros[Valid Ready Available[answer At]Safe Good StopAvailable]Free Block Unowned.
 destruct(C.complete V hash base gate ds jobs s who answer low high Valid Ready Available At Free Block Unowned)
 as[out[control[choice[Run[After[OutReady[OutAvailable[OutAt[OutFree[OutUnowned[OutBlock[Source[Outcome[Physical[Buffers Receipt]]]]]]]]]]]]]]].
 exists out,choice,control;split.
 - constructor.
   + eapply AP.history;eassumption.
   + constructor.
   + constructor;[exact After|exact OutReady|exact OutAvailable|eexists;exact OutAt|exact Safe|exact Good|exact StopAvailable].
   + exact OutUnowned.
   + exact OutBlock.
   + exact Source.
   + exact Buffers.
 - split;[exact Outcome|split;assumption].
Qed.
Theorem idle hash base gate ds jobs who s stop low high:
 S.Eligible V hash base gate ds jobs who s stop->AC.Free V who s->
 W.blocks(CE.cursor V s)who=(low,high)->M.owner(MP.mutex V(AS.shared V s))=None->
 exists out stopOut choice control events,
 S.Segment V hash base gate ds jobs who s out stop stopOut(N.mkState low high N.Request)choice control events /\ S.Endpoint V who choice out.
Proof.
 intros[Valid Ready Available[answer At]Safe[value Good]StopAvailable]Free Block Unowned.
 destruct(I.complete V hash base gate ds jobs s who answer low high stop value Valid Ready Available At Free Block Unowned Good Safe StopAvailable)
 as[out[stopOut[events[stopped[count[Physical[StopRun[Reply[AfterStop[Last[After[OutReady[OutAvailable[OutAt[Phase[OutUnowned[OutBlock[Source Frame]]]]]]]]]]]]]]]]]].
 exists out,stopOut,(IT.endpoint low high count),(IT.events stopped count),events;split.
 - constructor.
   + exact Physical.
   + exact StopRun.
   + constructor;[exact After|exact OutReady|exact OutAvailable|eexists;exact OutAt|exact AfterStop|exact Last|right;eexists;exact Reply].
   + exact OutUnowned.
   + exact OutBlock.
   + exact Source.
   + exact(proj1(proj2 Frame)).
 - unfold S.Endpoint,IT.endpoint;cbn[N.phase];destruct(IP.sleeping count);exact Phase.
Qed.
Theorem complete hash base gate ds jobs who s stop low high:
 S.Eligible V hash base gate ds jobs who s stop->AC.Free V who s->
 W.blocks(CE.cursor V s)who=(low,high)->M.owner(MP.mutex V(AS.shared V s))=None->
 exists out stopOut choice control events,
 S.Segment V hash base gate ds jobs who s out stop stopOut(N.mkState low high N.Stop)choice control events /\ S.Endpoint V who choice out.
Proof.
 intros Eligible Free Block Unowned.
 destruct(prelude hash base gate ds jobs who s stop low high Eligible Free Block Unowned)
 as[mid[stopMid[popped[first[events1[First MidFree]]]]]].
 destruct popped as[[key|]|].
 - exists mid,stopMid,(S.prelude_endpoint low high(Some(Some key))),first,events1;split;[exact First|exact MidFree].
 - destruct(cursor hash base gate ds jobs who mid stopMid low high
     (S.eligible First)MidFree(S.block First)(S.unowned First))
   as[after[choice[second[Second[Allowed[AfterFree Receipt]]]]]].
   assert(Joined:S.Segment V hash base gate ds jobs who s after stop stopMid(N.mkState low high N.Stop)choice(first++second)(events1++[]))by(eapply S.append;[exact First|exact Second]).
   destruct choice as[cl ch phase];destruct phase;cbn[C.Outcome N.phase]in Allowed;try contradiction.
   + exists after,stopMid,(N.mkState cl ch N.Stop),(first++second),(events1++[]);split;[exact Joined|exact AfterFree].
   + destruct(idle hash base gate ds jobs who after stopMid cl ch
       (S.eligible Joined)AfterFree(S.block Joined)(S.unowned Joined))
     as[out[stopOut[choice[third[events3[Third End]]]]]].
     exists out,stopOut,choice,((first++second)++third),((events1++[])++events3);split;[eapply S.append;[exact Joined|exact Third]|exact End].
   + exists after,stopMid,(N.mkState cl ch(N.Returned answer)),(first++second),(events1++[]);split;[exact Joined|exact AfterFree].
 - exists mid,stopMid,(S.prelude_endpoint low high None),first,events1;split;[exact First|exact MidFree].
Qed.
End Payload.
End SourceSchedulerNextReadyIteration.
Print Assumptions SourceSchedulerNextReadyIteration.complete.
