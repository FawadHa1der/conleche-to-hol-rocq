(** The report and exit drain are stored as closures using the existing typed
    reference protocol. Registering a closure performs no task observation. A later
    occupied get has a concrete path returning that exact stored program;
    only invoking it performs the report/drain task commands.
    These are local reference paths. Whole-driver placement, arbitrary
    concurrent callers and native reference/task storage remain open. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceStats SourceParallelTaskEffects SourceParallelTaskReport
 SourceTypedRefProtocol SourceTypedRefSwapCall
 SourceTypedRefGetCall SourceTypedRefOccupiedGet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelTaskRegistration.
Module P:=SourceTypedRefProtocol.
Module E:=SourceParallelTaskEffects.
Module T:=SourceParallelTaskReport.
Definition Report:=E.Program(option SourceStats.PoolRep).
Definition Drain:=E.Program unit.
Definition setReport who jobs tStart tEnd tasks before events after old:=
 SourceTypedRefSwapCall.Call Report unit who(T.report jobs tStart tEnd tasks)before events after old.
Definition setDrain who tasks before events after old:=
 SourceTypedRefSwapCall.Call Drain unit who(T.drain tasks)before events after old.
Theorem store_read(V:Type)who(value replacement:V)(before:P.State V unit):
 P.Good value before->SourceTypedRefGetCall.Available V unit who before->
 exists setEvents written old getEvents read,
 SourceTypedRefSwapCall.Call V unit who replacement before setEvents written old /\
 P.cell written=Some replacement /\
 SourceTypedRefGetCall.Call V unit who written getEvents read replacement /\
 P.Good replacement read /\ P.cell read=Some replacement /\
 length setEvents<=3 /\ length getEvents<=3.
Proof.
 intros Good Available.
 destruct(SourceTypedRefSwapCall.complete V unit who replacement before value Good Available)
 as[setEvents[written[old[Stored[SetBound[Ready Written]]]]]].
 assert(Cell:P.cell written=Some replacement).
 { destruct Stored as[mid[Invoke[Ticks[Cell Reply]]]];exact Cell. }
 destruct(SourceTypedRefOccupiedGet.complete V unit who written replacement Written Cell Ready)
 as[getEvents[read[Read[GetBound[Last[LastCell[After Frame]]]]]]].
 exists setEvents,written,old,getEvents,read.
 split;[exact Stored|split;[exact Cell|split;[exact Read|split;[exact Last|split;[exact LastCell|split;assumption]]]]].
Qed.
Theorem report_registration who jobs tStart tEnd tasks value before:
 P.Good value before->SourceTypedRefGetCall.Available Report unit who before->
 exists setEvents written old getEvents read,
 setReport who jobs tStart tEnd tasks before setEvents written old /\
 SourceTypedRefGetCall.Call Report unit who written getEvents read(T.report jobs tStart tEnd tasks) /\
 P.cell read=Some(T.report jobs tStart tEnd tasks).
Proof.
 intros Good Available.
 destruct(store_read Report who value(T.report jobs tStart tEnd tasks)before Good Available)
 as[setEvents[written[old[getEvents[read[Stored[Cell[Read[Last[LastCell Bounds]]]]]]]]]].
 exists setEvents,written,old,getEvents,read;split;[exact Stored|split;assumption].
Qed.
Theorem drain_registration who tasks value before:
 P.Good value before->SourceTypedRefGetCall.Available Drain unit who before->
 exists setEvents written old getEvents read,
 setDrain who tasks before setEvents written old /\
 SourceTypedRefGetCall.Call Drain unit who written getEvents read(T.drain tasks) /\
 P.cell read=Some(T.drain tasks).
Proof.
 intros Good Available.
 destruct(store_read Drain who value(T.drain tasks)before Good Available)
 as[setEvents[written[old[getEvents[read[Stored[Cell[Read[Last[LastCell Bounds]]]]]]]]]].
 exists setEvents,written,old,getEvents,read;split;[exact Stored|split;assumption].
Qed.
End SourceParallelTaskRegistration.
