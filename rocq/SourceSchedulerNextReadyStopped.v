(** Once stop is true, entering nextReady performs its real get and
    returns none. It leaves the actual queue, cursor, counters and local
    bounds unchanged. This is about a fresh call, not an old false reply. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerNextReadySegment SourceSchedulerStoppedRead.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerNextReadyStopped.
Section Payload.
Context(V:Type).
Theorem complete hash base gate ds jobs who s stop low high:
 SourceSchedulerNextReadySegment.Eligible V hash base gate ds jobs who s stop->SourceSchedulerNextReadySegment.P.Good true stop->SourceSchedulerNextReadySegment.AC.Free V who s->
 SourceSchedulerNextReadySegment.W.blocks(SourceSchedulerNextReadySegment.CE.cursor V s)who=(low,high)->SourceSchedulerNextReadySegment.M.owner(SourceSchedulerNextReadySegment.MP.mutex V(SourceSchedulerNextReadySegment.AS.shared V s))=None->exists stopOut events,
 SourceSchedulerNextReadySegment.Segment V hash base gate ds jobs who s s stop stopOut(SourceSchedulerNextReadySegment.N.mkState low high SourceSchedulerNextReadySegment.N.Stop)(SourceSchedulerNextReadySegment.N.mkState low high(SourceSchedulerNextReadySegment.N.Returned None))[SourceSchedulerNextReadySegment.N.ReadStop true]events /\
 length events<=6 /\ SourceSchedulerNextReadySegment.P.Good true stopOut /\ SourceSchedulerNextReadySegment.AC.Free V who s.
Proof.
 intros[Valid Ready Available Actor Safe OldGood StopAvailable]Good Free Block Unowned.
 destruct(SourceSchedulerStoppedRead.get stop who Good Safe StopAvailable)as[events[stopOut[Run[Bound[Reply[After AfterSafe]]]]]].
 exists stopOut,events;split.
 - constructor.
   + constructor.
   + exact Run.
   + constructor;[exact Valid|exact Ready|exact Available|exact Actor|exact AfterSafe|exists true;exact After|right;eexists;exact Reply].
   + exact Unowned.
   + exact Block.
   + apply SourceSchedulerNextReadySegment.T.one;reflexivity.
   + reflexivity.
 - split;[exact Bound|split;assumption].
Qed.
End Payload.
End SourceSchedulerNextReadyStopped.
Print Assumptions SourceSchedulerNextReadyStopped.complete.
