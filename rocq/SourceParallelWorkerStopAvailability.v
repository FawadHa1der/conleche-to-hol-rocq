(** New source preparation, not yet compiled or kernel accepted.
    The outer worker's only selected stop calls are Get calls at StopWaiting.
    Derive reference availability from the initialized combined history rather
    than assuming a replacement stop cell or an independently initialized read.
    Primitive holder progress is lifted back to actual stored worker PCs.
    This proves a wait-entry prerequisite and the existing nextReady stop
    prelude; mutex/count/wait placement and fairness remain separate. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceDeferredBase.
From ConLeche Require Import SourceParallelWorkerClaimMachine
 SourceParallelWorkerClaimAllocation SourceParallelCallerMachine
 SourceParallelInstallSpawnPrefix SourceTypedRefProtocol SourceTypedRefHistory
 SourceTypedRefThreadFrames SourceTypedRefGetCall SourceTypedRefTickRuns.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelWorkerStopAvailability.
Module W:=SourceParallelWorkerClaimMachine.
Module C:=SourceParallelCallerMachine.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module G:=SourceTypedRefGetCall.
Module T:=SourceTypedRefTickRuns.
Definition reference s:=C.stop W.Value(W.common s).
Definition expected pc:=match pc with W.StopWaiting _ _ _=>true|_=>false end.
Definition busy(table:nat->option W.Task) actor:=match table actor with
 |None=>false|Some value=>expected(W.workerPC value)end.
Definition Tracked s:=forall actor,busy(W.workers s)actor=false->
 G.Available bool unit actor(reference s).
Lemma busy_same table actor value:
 busy(W.put table actor value)actor=expected(W.workerPC value).
Proof. unfold busy;rewrite W.put_same;reflexivity. Qed.
Lemma busy_other table actor value observer:observer<>actor->
 busy(W.put table actor value)observer=busy table observer.
Proof. intro Different;unfold busy;rewrite W.put_other by exact Different;reflexivity. Qed.
Lemma available_frame actor before after:
 P.threads after actor=P.threads before actor->
 G.Available bool unit actor before->G.Available bool unit actor after.
Proof. intro Same;unfold G.Available;rewrite Same;exact(fun Before=>Before). Qed.
Lemma updated_same s actor old value runtime:
 W.workers s actor=old->Tracked s->
 (match old with None=>false|Some task=>expected(W.workerPC task)end)=expected(W.workerPC value)->
 reference(W.updated s actor value runtime)=reference s->
 Tracked(W.updated s actor value runtime).
Proof.
 intros At Before Kind Ref observer Need;rewrite Ref;apply Before.
 change(busy(W.put(W.workers s)actor value)observer=false)in Need.
 destruct(Nat.eq_dec observer actor)as[Equal|Different].
 - subst observer;rewrite busy_same in Need;unfold busy;rewrite At,Kind;exact Need.
 - rewrite busy_other in Need by exact Different;exact Need.
Qed.
Lemma updated_waiting s actor birth timing low high runtime:
 Tracked s->
 (forall observer,observer<>actor->
  P.threads(reference(W.updated s actor(W.task birth(W.StopWaiting timing low high))runtime))observer=
  P.threads(reference s)observer)->
 Tracked(W.updated s actor(W.task birth(W.StopWaiting timing low high))runtime).
Proof.
 intros Before Frame observer Need.
 change(busy(W.put(W.workers s)actor(W.task birth(W.StopWaiting timing low high)))observer=false)in Need.
 destruct(Nat.eq_dec observer actor)as[Equal|Different].
 - subst observer;rewrite busy_same in Need;discriminate.
 - eapply available_frame;[apply Frame;exact Different|apply Before].
   rewrite busy_other in Need by exact Different;exact Need.
Qed.
Lemma updated_available s actor value runtime:
 Tracked s->G.Available bool unit actor(reference(W.updated s actor value runtime))->
 (forall observer,observer<>actor->
  P.threads(reference(W.updated s actor value runtime))observer=P.threads(reference s)observer)->
 Tracked(W.updated s actor value runtime).
Proof.
 intros Before Own Frame observer Need.
 change(busy(W.put(W.workers s)actor value)observer=false)in Need.
 destruct(Nat.eq_dec observer actor)as[Equal|Different].
 - subst observer;exact Own.
 - eapply available_frame;[apply Frame;exact Different|apply Before].
   rewrite busy_other in Need by exact Different;exact Need.
Qed.
Lemma waiting_actor s actor:busy(W.workers s)actor=true->exists birth timing low high,
 W.workers s actor=Some(W.task birth(W.StopWaiting timing low high)).
Proof.
 unfold busy;destruct(W.workers s actor)as[[birth pc]|]eqn:At;[|discriminate].
 cbn[W.workerPC];destruct pc;cbn[expected];try discriminate;
 intro Busy;eexists;exists timing,low,high;reflexivity.
Qed.
Section Program.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs sharedId:nat)(noMark:bool).
Theorem step before actor after:
 W.Step ds hash base gate jobs sharedId noMark before actor after->
 SourceParallelWorkerClaimAllocation.Future before->Tracked before->Tracked after.
Proof.
 intro Run;destruct Run as[s time At|s time lane handles At Inside|s time handles At|
 s actor birth timing key low high At|s actor birth timing low high At|
 s actor birth timing cont low high key At Missing|
 s actor birth timing cont low high key next At Free Physical|
 s actor birth timing cont low high key next At Pending Physical|
 s actor birth timing cont low high key cell answer At Pending Cell Reply|
 s actor birth timing cont low high key answer At|
 s actor birth timing low high raw At Invoke|
 s actor birth timing low high raw event At Tick|
 s actor birth timing low high answer At Reply|
 s actor birth timing low high previous At Returned Free|
 s actor birth timing low high next At Queue|
 s actor birth timing low high answer At Returned|
 s actor birth timing low high At Inside|
 s actor birth timing low high raw At Empty Invoke|
 s actor birth timing low high raw event At Tick|
 s actor birth timing low high key At Reply|
 s actor birth timing low high key local cell next At Inside Take Cell Request|
 s actor birth timing low high key At Outside Empty|
 s actor birth timing low high key cell next event At Cell Tick|
 s actor birth timing low high key cell next index answer At Cell Reply];intros Future Before.
 - exact Before.
 - assert(Empty:W.workers s(S lane)=None).
   { unfold SourceParallelWorkerClaimAllocation.Future in Future;rewrite At in Future;
     apply Future;apply Nat.le_refl. }
   eapply(updated_same s);[exact Empty|exact Before|reflexivity|reflexivity].
 - exact Before.
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before| |reflexivity];destruct answer;reflexivity.
 - apply updated_waiting;[exact Before|intros observer Different].
   eapply SourceTypedRefThreadFrames.invoke_other;[exact Invoke|exact Different].
 - apply updated_waiting;[exact Before|intros observer Different].
   eapply SourceTypedRefThreadFrames.tick_other;[exact Tick|exact Different].
 - apply updated_available;[exact Before|right;exists(inl answer);exact Reply|intros;reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before| |reflexivity];destruct answer;reflexivity.
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before| |reflexivity];destruct answer;reflexivity.
Qed.
Theorem reachable stride programs actors after:
 W.Runs ds hash base gate jobs sharedId noMark
 (W.initial ds hash base gate jobs stride programs)actors after->Tracked after.
Proof.
 intro Run.
 assert(Initial:SourceParallelWorkerClaimAllocation.Future(W.initial ds hash base gate jobs stride programs) /\
  Tracked(W.initial ds hash base gate jobs stride programs)).
 { split;[intro;reflexivity|intros actor Need;left;reflexivity]. }
 revert Initial;induction Run as[s|s actor mid actors after First Rest IH];intros[Future Before];[exact Before|].
 apply IH;split.
 - eapply SourceParallelWorkerClaimAllocation.future_step;[exact First|exact Future].
 - eapply step;[exact First|exact Future|exact Before].
Qed.
Theorem selected_available stride programs actors s actor birth pc:
 W.Runs ds hash base gate jobs sharedId noMark
 (W.initial ds hash base gate jobs stride programs)actors s->
 W.workers s actor=Some(W.task birth pc)->expected pc=false->
 G.Available bool unit actor(reference s).
Proof.
 intros History At Kind;apply(reachable stride programs actors s History actor).
 unfold busy;rewrite At;exact Kind.
Qed.
(** This is a property of the actual WaitBoundary state. It does not execute
    the second stop.get before the source has acquired its scheduler lock. *)
Theorem wait_entry stride programs actors s actor birth timing low high:
 W.Runs ds hash base gate jobs sharedId noMark
 (W.initial ds hash base gate jobs stride programs)actors s->
 W.workers s actor=Some(W.task birth(W.WaitBoundary timing low high))->
 G.Available bool unit actor(reference s).
Proof. intros History At;eapply selected_available;[exact History|exact At|reflexivity]. Qed.
Theorem projection before actor after:
 W.Step ds hash base gate jobs sharedId noMark before actor after->
 reference after=reference before \/ exists event,H.Step bool unit(reference before)event(reference after).
Proof.
 intro Run;destruct Run;try(left;reflexivity);right.
 - exists P.Silent;eapply H.call;eassumption.
 - exists event;eapply H.advance;eassumption.
Qed.
Theorem history before actors after:
 W.Runs ds hash base gate jobs sharedId noMark before actors after->
 exists events,H.Runs bool unit(reference before)events(reference after).
Proof.
 intro Run;induction Run as[s|s actor mid actors after First Rest IH].
 - exists[];constructor.
 - destruct IH as[events Tail];destruct(projection s actor mid First)as[Same|[event Actual]].
   + exists events;rewrite<-Same;exact Tail.
   + exists(event::events);eapply H.more;[exact Actual|exact Tail].
Qed.
Theorem reference_good stride programs actors s:
 W.Runs ds hash base gate jobs sharedId noMark
 (W.initial ds hash base gate jobs stride programs)actors s->
 exists value,P.Good value(reference s).
Proof.
 intro History;destruct(history _ _ _ History)as[events Actual].
 change(H.Runs bool unit(P.initial false)events(reference s))in Actual.
 destruct(H.initialized bool unit false events(reference s)Actual)as[value[Observed Good]].
 exists value;exact Good.
Qed.
(** Every primitive tick that can advance this stop reference belongs to
    an actual stored StopWaiting worker. This includes a foreign holder
    whose release a finite Get execution may need before its own reader. *)
Theorem selected_tick s actor raw event:
 Tracked s->P.tick actor(reference s)=Some(raw,event)->exists after,
 W.Step ds hash base gate jobs sharedId noMark s actor after /\
 reference after=raw /\ (forall observer,W.workers after observer=W.workers s observer) /\ Tracked after.
Proof.
 intros Before Tick.
 assert(Busy:busy(W.workers s)actor=true).
 { destruct(busy(W.workers s)actor)eqn:Kind;[reflexivity|].
   destruct(Before actor Kind)as[Idle|[answer Returned]];
   unfold P.tick in Tick;rewrite Idle in Tick||rewrite Returned in Tick;discriminate. }
 destruct(waiting_actor s actor Busy)as[birth[timing[low[high At]]]].
 exists(W.updated s actor(W.task birth(W.StopWaiting timing low high))(W.stopped(W.common s)raw)).
 split;[eapply W.stop_tick;[exact At|exact Tick]|split;[reflexivity|split]].
 - intro observer;change(W.put(W.workers s)actor(W.task birth(W.StopWaiting timing low high))observer=W.workers s observer).
   destruct(Nat.eq_dec observer actor)as[Equal|Different].
   + subst observer;rewrite W.put_same;exact(eq_sym At).
   + apply W.put_other;exact Different.
 - apply updated_waiting;[exact Before|intros observer Different].
   eapply SourceTypedRefThreadFrames.tick_other;[exact Tick|exact Different].
Qed.
Theorem ticks raw events out:
 T.Runs bool unit raw events out->forall s,reference s=raw->Tracked s->exists after,
 W.Runs ds hash base gate jobs sharedId noMark s(map fst events)after /\
 reference after=out /\ (forall observer,W.workers after observer=W.workers s observer) /\ Tracked after.
Proof.
 intro Run;induction Run as[raw|raw actor event mid events out Tick Tail IH];intros s Ref Before.
 - exists s;split;[constructor|split;[exact Ref|split;[intro;reflexivity|exact Before]]].
 - assert(Actual:P.tick actor(reference s)=Some(mid,event))by(rewrite Ref;exact Tick).
   destruct(selected_tick s actor mid event Before Actual)as[next[First[Middle[Frame TrackedNext]]]].
   destruct(IH next Middle TrackedNext)as[after[Rest[Final[Frames TrackedAfter]]]].
   exists after;split;[cbn[map fst];eapply W.more;[exact First|exact Rest]|split;[exact Final|split]].
   + intro observer;rewrite Frames;apply Frame.
   + exact TrackedAfter.
Qed.
Lemma append before first mid second after:
 W.Runs ds hash base gate jobs sharedId noMark before first mid->
 W.Runs ds hash base gate jobs sharedId noMark mid second after->
 W.Runs ds hash base gate jobs sharedId noMark before(first++second)after.
Proof.
 intro Run;induction Run as[s|s actor middle actors finish First Rest IH];intro Tail;
 [exact Tail|eapply W.more;[exact First|apply IH;exact Tail]].
Qed.
(** A finite legal schedule, not a fairness or termination assertion.
    The Get call is derived from initialized resources, including any
    foreign holder's actual worker PC, and the branch uses Returned. *)
Theorem selected_complete stride programs actors s actor birth timing low high:
 W.Runs ds hash base gate jobs sharedId noMark
 (W.initial ds hash base gate jobs stride programs)actors s->
 W.workers s actor=Some(W.task birth(W.StopBegin timing low high))->
 exists events after answer,
 W.Runs ds hash base gate jobs sharedId noMark s(actor::map fst events++[actor])after /\
 length events<=5 /\ G.Call bool unit actor(reference s)events(reference after)answer /\
 W.workers after actor=Some(W.task birth(if answer then W.Returning timing low high else W.PopBoundary timing low high)) /\
 (forall observer,observer<>actor->W.workers after observer=W.workers s observer).
Proof.
 intros History At.
 pose proof(reachable stride programs actors s History)as Before.
 destruct(reference_good stride programs actors s History)as[value Good].
 assert(Available:G.Available bool unit actor(reference s)).
 { eapply selected_available;[exact History|exact At|reflexivity]. }
 destruct(G.complete bool unit actor(reference s)value Good Available)
  as[events[raw[answer[Call[Bound[AfterAvailable Last]]]]]].
 destruct Call as[mid[Invoke[TickRun Reply]]].
 set(entered:=W.updated s actor(W.task birth(W.StopWaiting timing low high))(W.stopped(W.common s)mid)).
 assert(Entry:W.Step ds hash base gate jobs sharedId noMark s actor entered)
  by(unfold entered;eapply W.stop_invoke;[exact At|exact Invoke]).
 assert(Entered:Tracked entered).
 { unfold entered;apply updated_waiting;[exact Before|intros observer Different].
   eapply SourceTypedRefThreadFrames.invoke_other;[exact Invoke|exact Different]. }
 destruct(ticks mid events raw TickRun entered eq_refl Entered)
  as[read[Read[Ref[Frames TrackedRead]]]].
 assert(Waiting:W.workers read actor=Some(W.task birth(W.StopWaiting timing low high))).
 { rewrite Frames;unfold entered;apply W.put_same. }
 assert(Returned:P.threads(reference read)actor=P.Returned(inl answer))by(rewrite Ref;exact Reply).
 set(after:=W.updated read actor(W.task birth(if answer then W.Returning timing low high else W.PopBoundary timing low high))(W.common read)).
 assert(Branch:W.Step ds hash base gate jobs sharedId noMark read actor after)
  by(unfold after;eapply W.stop_reply;[exact Waiting|exact Returned]).
 exists events,after,answer;split.
 - eapply W.more;[exact Entry|eapply append;[exact Read|eapply W.more;[exact Branch|constructor]]].
 - split;[exact Bound|split].
   + exists mid;split;[exact Invoke|split].
     * change(T.Runs bool unit mid events(reference read));rewrite Ref;exact TickRun.
     * change(P.threads(reference read)actor=P.Returned(inl answer));exact Returned.
   + split;[unfold after;apply W.put_same|intros observer Different].
     unfold after;cbn[W.updated W.workers];rewrite W.put_other by exact Different.
     rewrite Frames;unfold entered;cbn[W.updated W.workers];apply W.put_other;exact Different.
Qed.
End Program.
End SourceParallelWorkerStopAvailability.
Print Assumptions SourceParallelWorkerStopAvailability.wait_entry.
Print Assumptions SourceParallelWorkerStopAvailability.selected_complete.
