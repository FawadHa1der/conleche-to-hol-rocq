(** New source preparation, not yet compiled or kernel accepted.
    The existing outer prefix derives every queue caller's mutex protocol
    and a returned queue local for each actor outside PopRunning. At the
    actual WaitBoundary these imply same-mutex request readiness and actual
    raw deferred-count reference availability. They do not imply that the
    mutex is unowned, that the count is zero, or that a wait has executed.
    The all-caller protocol is deliberately scoped to the old outer prefix;
    a later held-mutex idle read needs a distinct phase-sensitive invariant. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceDeferredBase SourceParallelInstallBody
 SourceParallelInstallSpawnPrefix SourceParallelWorkerClaimMachine
 SourceParallelWorkerClaimAllocation SourceParallelCallerMachine
 SourcePromiseFineRecordAction SourcePromiseConcreteRecordStep SourcePromiseSelectedQueuePrimitives
 SourcePromiseSelectedCursorPrimitives SourceSchedulerQueueActorState
 SourceSchedulerQueueActorCounterTicks SourceSchedulerQueueActorPaths
 SourceSchedulerQueueActorExecution SourceSchedulerQueueActorCallEntry
 SourceSchedulerQueueActorMutexExecution SourceSchedulerQueueActorMutexProtocol
 SourceSchedulerQueueActorCallerProtocol SourceSchedulerQueueActorAmbientExecution
 SourceSchedulerActorQuiet SourceSchedulerDeferredCallerState
 SourceDeferredCallerProgram SourceDeferredCallerLockGrammar
 SourceSchedulerRawDeferredState SourceDeferredConcurrentRefs SourceSchedulerDeferredLock
 SourceSchedulerMutex SourceSchedulerIdleMutexFacts SourceTypedRefProtocol
 SourceTypedRefHistory SourceTypedRefGetCall.
Unset Implicit Arguments.
Module SourceParallelWorkerQueueMutexAvailability.
Module W:=SourceParallelWorkerClaimMachine.
Module Q:=SourceSchedulerQueueActorState.
Module CT:=SourceSchedulerQueueActorCounterTicks.
Module MP:=SourceSchedulerQueueActorMutexProtocol.
Module ME:=SourceSchedulerQueueActorMutexExecution.
Module M:=SourceSchedulerMutex.
Module R:=SourceSchedulerRawDeferredState.
Module D:=SourceDeferredConcurrentRefs.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module G:=SourceTypedRefGetCall.
Definition Packet:=SourceParallelInstallBody.Packet.
Definition Framed V before after:=CT.Locals V before after /\ CT.Physical V before after.
Lemma caller_frame V before after observer:CT.Locals V before after->
 Q.caller V observer after=Q.rebase V(Q.caller V observer before)(Q.shared V after).
Proof.
 intro Locals;unfold Q.caller,Q.rebase;rewrite Q.local_at,Locals;reflexivity.
Qed.
Lemma protocol_frame V before after:Framed V before after->ME.Valid V before->ME.Valid V after.
Proof.
 intros[Locals[Raw Transaction]]Before observer;rewrite(caller_frame V before after observer Locals).
 apply MP.rebase;[|exact(Before observer)].
 rewrite Q.shared_caller;unfold MP.phase,MP.mutex;rewrite Raw;reflexivity.
Qed.
Theorem record_frame ds hash base gate jobs key action before after:
 SourcePromiseConcreteRecordStep.run ds hash base gate jobs key action before=Some after->
 Framed Packet before after.
Proof.
 intro Run;destruct(SourcePromiseConcreteRecordStep.decoded ds hash base gate jobs key action before after Run)
  as[cell[next[event[frames[At[Call[Activate Equal]]]]]]];subst after.
 split;[intro;reflexivity|split;reflexivity].
Qed.
Theorem cursor_frame V ds actor before after:
 SourcePromiseSelectedCursorPrimitives.Step V ds actor before after->Framed V before after.
Proof. intro Run;destruct Run;(split;[intro;reflexivity|split;reflexivity]). Qed.
Theorem pop_primitive V hash base gate ds jobs actor before after:
 SourcePromiseSelectedQueuePrimitives.Step V hash base gate ds jobs actor before after->
 SourceSchedulerQueueActorExecution.Step V hash base gate ds jobs before after.
Proof.
 intro Run;destruct Run.
 - apply SourceSchedulerQueueActorExecution.command;assumption.
 - eapply SourceSchedulerQueueActorExecution.count_tick;eassumption.
 - eapply SourceSchedulerQueueActorExecution.tree_tick;eassumption.
Qed.
Theorem pop_other V hash base gate ds jobs actor before after observer:
 SourcePromiseSelectedQueuePrimitives.Step V hash base gate ds jobs actor before after->observer<>actor->
 Q.actors V after observer=Q.actors V before observer.
Proof.
 intro Run;destruct Run;intro Different;try reflexivity.
 apply SourceSchedulerQueueActorPaths.other;exact Different.
Qed.
Lemma entry_other V call actor before observer:observer<>actor->
 Q.actors V(SourceSchedulerQueueActorCallEntry.enter V call actor before)observer=Q.actors V before observer.
Proof.
 intro Different;unfold SourceSchedulerQueueActorCallEntry.enter;cbn[Q.actors].
 apply Nat.eqb_neq in Different;rewrite Different;reflexivity.
Qed.
Definition Protocol s:=ME.Valid Packet(W.scheduler s).
Definition expected pc:=match pc with W.PopRunning _ _ _=>true|_=>false end.
Definition busy(table:nat->option W.Task) actor:=match table actor with
 |None=>false|Some value=>expected(W.workerPC value)end.
Definition Returned s actor:=exists answer,
 Q.actors Packet(W.scheduler s)actor=Q.Ready(SourceDeferredCallerProgram.Return answer).
Definition Tracked s:=forall actor,busy(W.workers s)actor=false->Returned s actor.
Lemma busy_same table actor value:
 busy(W.put table actor value)actor=expected(W.workerPC value).
Proof. unfold busy;rewrite W.put_same;reflexivity. Qed.
Lemma busy_other table actor value observer:observer<>actor->
 busy(W.put table actor value)observer=busy table observer.
Proof. intro Different;unfold busy;rewrite W.put_other by exact Different;reflexivity. Qed.
Lemma returned_frame before after actor:
 Q.actors Packet(W.scheduler after)actor=Q.actors Packet(W.scheduler before)actor->
 Returned before actor->Returned after actor.
Proof. intro Local;unfold Returned;rewrite Local;exact(fun Before=>Before). Qed.
Lemma updated_same s actor old value runtime:
 W.workers s actor=old->Tracked s->
 (match old with None=>false|Some task=>expected(W.workerPC task)end)=expected(W.workerPC value)->
 CT.Locals Packet(W.scheduler s)(W.scheduler(W.updated s actor value runtime))->
 Tracked(W.updated s actor value runtime).
Proof.
 intros At Before Kind Locals observer Need;apply returned_frame with(before:=s);[apply Locals|apply Before].
 change(busy(W.put(W.workers s)actor value)observer=false)in Need.
 destruct(Nat.eq_dec observer actor)as[Equal|Different].
 - subst observer;rewrite busy_same in Need;unfold busy;rewrite At,Kind;exact Need.
 - rewrite busy_other in Need by exact Different;exact Need.
Qed.
Lemma updated_running s actor birth timing low high runtime:
 Tracked s->
 (forall observer,observer<>actor->
  Q.actors Packet(W.scheduler(W.updated s actor(W.task birth(W.PopRunning timing low high))runtime))observer=
  Q.actors Packet(W.scheduler s)observer)->
 Tracked(W.updated s actor(W.task birth(W.PopRunning timing low high))runtime).
Proof.
 intros Before Frame observer Need.
 change(busy(W.put(W.workers s)actor(W.task birth(W.PopRunning timing low high)))observer=false)in Need.
 destruct(Nat.eq_dec observer actor)as[Equal|Different].
 - subst observer;rewrite busy_same in Need;discriminate.
 - apply returned_frame with(before:=s);[apply Frame;exact Different|apply Before].
   rewrite busy_other in Need by exact Different;exact Need.
Qed.
Lemma updated_returned s actor value runtime:
 Tracked s->Returned(W.updated s actor value runtime)actor->
 (forall observer,observer<>actor->
  Q.actors Packet(W.scheduler(W.updated s actor value runtime))observer=Q.actors Packet(W.scheduler s)observer)->
 Tracked(W.updated s actor value runtime).
Proof.
 intros Before Own Frame observer Need.
 change(busy(W.put(W.workers s)actor value)observer=false)in Need.
 destruct(Nat.eq_dec observer actor)as[Equal|Different].
 - subst observer;exact Own.
 - apply returned_frame with(before:=s);[apply Frame;exact Different|apply Before].
   rewrite busy_other in Need by exact Different;exact Need.
Qed.
Section Program.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs sharedId:nat)(noMark:bool).
Theorem protocol_step before actor after:
 W.Step ds hash base gate jobs sharedId noMark before actor after->Protocol before->Protocol after.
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
 s actor birth timing low high previous At ReturnedControl Free|
 s actor birth timing low high next At Queue|
 s actor birth timing low high answer At ReturnedControl|
 s actor birth timing low high At Inside|
 s actor birth timing low high raw At Empty Invoke|
 s actor birth timing low high raw event At Tick|
 s actor birth timing low high key At Reply|
 s actor birth timing low high key local cell next At Inside Take Cell Request|
 s actor birth timing low high key At Outside Empty|
 s actor birth timing low high key cell next event At Cell Tick|
 s actor birth timing low high key cell next index answer At Cell Reply];intro Before;
 try solve[exact Before];
 try solve[apply protocol_frame with(before:=W.scheduler s);
  [split;[intro;reflexivity|split;reflexivity]|exact Before]].
 - apply protocol_frame with(before:=W.scheduler s);[eapply record_frame;exact Physical|exact Before].
 - apply protocol_frame with(before:=W.scheduler s);[eapply record_frame;exact Physical|exact Before].
 - eapply SourceSchedulerQueueActorCallEntry.protocol;[exact ReturnedControl|exact Before].
 - eapply ME.one;[eapply pop_primitive;exact Queue|exact Before].
Qed.
Theorem protocol_reachable stride programs actors after:
 W.Runs ds hash base gate jobs sharedId noMark
 (W.initial ds hash base gate jobs stride programs)actors after->Protocol after.
Proof.
 intro Run.
 assert(Initial:Protocol(W.initial ds hash base gate jobs stride programs)).
 { unfold Protocol,ME.Valid;intro observer;apply MP.initialized;constructor. }
 revert Initial;induction Run as[s|s actor mid actors after First Rest IH];intro Before;[exact Before|].
 apply IH;eapply protocol_step;[exact First|exact Before].
Qed.
Theorem tracked_step before actor after:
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
 s actor birth timing low high previous At ReturnedControl Free|
 s actor birth timing low high next At Queue|
 s actor birth timing low high answer At ReturnedControl|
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
   eapply(updated_same s);[exact Empty|exact Before|reflexivity|intro;reflexivity].
 - exact Before.
 - eapply(updated_same s);[exact At|exact Before|reflexivity|intro;reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|intro;reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|intro;reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|].
   exact(proj1(record_frame ds hash base gate jobs key(SourcePromiseFineRecordAction.Claim actor)(W.scheduler s)next Physical)).
 - eapply(updated_same s);[exact At|exact Before|reflexivity|].
   exact(proj1(record_frame ds hash base gate jobs key(SourcePromiseFineRecordAction.Tick actor)(W.scheduler s)next Physical)).
 - eapply(updated_same s);[exact At|exact Before|reflexivity|intro;reflexivity].
 - eapply(updated_same s);[exact At|exact Before| |intro;reflexivity];destruct answer;reflexivity.
 - eapply(updated_same s);[exact At|exact Before|reflexivity|intro;reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|intro;reflexivity].
 - eapply(updated_same s);[exact At|exact Before| |intro;reflexivity];destruct answer;reflexivity.
 - apply updated_running;[exact Before|intros observer Different].
   apply entry_other;exact Different.
 - apply updated_running;[exact Before|intros observer Different].
   eapply pop_other;[exact Queue|exact Different].
 - apply updated_returned;[exact Before|exists answer;exact ReturnedControl|intros;reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|intro;reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|intro;reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|intro;reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|intro;reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|intro;reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|intro;reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|intro;reflexivity].
 - eapply(updated_same s);[exact At|exact Before| |intro;reflexivity];destruct answer;reflexivity.
Qed.
Theorem tracked_reachable stride programs actors after:
 W.Runs ds hash base gate jobs sharedId noMark
 (W.initial ds hash base gate jobs stride programs)actors after->Tracked after.
Proof.
 intro Run.
 assert(Initial:SourceParallelWorkerClaimAllocation.Future(W.initial ds hash base gate jobs stride programs) /\
  Tracked(W.initial ds hash base gate jobs stride programs)).
 { split;[intro;reflexivity|intros actor Need;exists None;reflexivity]. }
 revert Initial;induction Run as[s|s actor mid actors after First Rest IH];intros[Future Before];[exact Before|].
 apply IH;split.
 - eapply SourceParallelWorkerClaimAllocation.future_step;[exact First|exact Future].
 - eapply tracked_step;[exact First|exact Future|exact Before].
Qed.
Theorem selected_returned stride programs actors s actor birth pc:
 W.Runs ds hash base gate jobs sharedId noMark
 (W.initial ds hash base gate jobs stride programs)actors s->
 W.workers s actor=Some(W.task birth pc)->expected pc=false->Returned s actor.
Proof.
 intros History At Kind;apply(tracked_reachable stride programs actors s History actor).
 unfold busy;rewrite At;exact Kind.
Qed.
Definition mutex s:=MP.mutex Packet(Q.shared Packet(W.scheduler s)).
Definition count_reference s:=D.count_ref(R.raw Packet(Q.shared Packet(W.scheduler s))).
Theorem selected_free stride programs actors s actor birth pc:
 W.Runs ds hash base gate jobs sharedId noMark
 (W.initial ds hash base gate jobs stride programs)actors s->
 W.workers s actor=Some(W.task birth pc)->expected pc=false->
 M.threads(mutex s)actor=M.Idle \/ M.threads(mutex s)actor=M.Released.
Proof.
 intros History At Kind;destruct(selected_returned stride programs actors s actor birth pc History At Kind)as[answer ReturnedControl].
 pose proof(protocol_reachable stride programs actors s History actor)as ProtocolNow.
 exact(SourceSchedulerQueueActorCallerProtocol.returned Packet actor(W.scheduler s)answer ProtocolNow ReturnedControl).
Qed.
(** This proves request readiness, not successful acquisition and not an
    outer wait transition. The primitive request preserves the actual owner. *)
Theorem wait_request stride programs actors s actor birth timing low high:
 W.Runs ds hash base gate jobs sharedId noMark
 (W.initial ds hash base gate jobs stride programs)actors s->
 W.workers s actor=Some(W.task birth(W.WaitBoundary timing low high))->exists requested,
 M.begin actor(mutex s)=Some requested /\
 M.owner requested=M.owner(mutex s) /\ M.threads requested actor=M.Acquiring.
Proof.
 intros History At.
 pose proof(selected_free stride programs actors s actor birth(W.WaitBoundary timing low high)History At eq_refl)as Free.
 assert(Request:exists requested,M.begin actor(mutex s)=Some requested).
 { unfold M.begin;destruct Free as[Idle|Released];[rewrite Idle|rewrite Released];eexists;reflexivity. }
 destruct Request as[requested Call];exists requested;split;[exact Call|].
 exact(SourceSchedulerIdleMutexFacts.requested actor(mutex s)requested Call).
Qed.
Section Semantics.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)(parts:nat).
Theorem selected_count_available stride programs actors s actor birth pc:
 W.Runs ds hash base gate jobs sharedId noMark
 (W.initial ds hash base gate jobs stride programs)actors s->
 W.workers s actor=Some(W.task birth pc)->expected pc=false->
 G.Available nat unit actor(count_reference s).
Proof.
 intros History At Kind.
 destruct(selected_returned stride programs actors s actor birth pc History At Kind)as[answer ReturnedControl].
 pose proof(W.initialized_scheduler mode fuel pins ds hash parts base gate jobs sharedId noMark stride programs actors s History)as Physical.
 pose proof(proj1(proj2 Physical)actor)as Quiet.
 change(SourceSchedulerActorQuiet.Valid Packet actor
  (Q.assemble Packet(Q.shared Packet(W.scheduler s))
   (Q.actors Packet(W.scheduler s)actor)))in Quiet.
 rewrite ReturnedControl in Quiet;exact(proj2 Quiet).
Qed.
(** These are available resources in one actual initialized WaitBoundary
    state. No count call is executed before lock acquisition/stop testing,
    and no particular returned count or unowned-mutex premise is assumed. *)
Theorem wait_resources stride programs actors s actor birth timing low high:
 W.Runs ds hash base gate jobs sharedId noMark
 (W.initial ds hash base gate jobs stride programs)actors s->
 W.workers s actor=Some(W.task birth(W.WaitBoundary timing low high))->
 (M.threads(mutex s)actor=M.Idle \/ M.threads(mutex s)actor=M.Released) /\
 G.Available nat unit actor(count_reference s) /\
 exists raw,H.invoke nat unit actor H.Get(count_reference s)=Some raw.
Proof.
 intros History At.
 pose proof(selected_count_available stride programs actors s actor birth(W.WaitBoundary timing low high)History At eq_refl)as Available.
 split.
 - exact(selected_free stride programs actors s actor birth(W.WaitBoundary timing low high)History At eq_refl).
 - split;[exact Available|].
   unfold H.invoke;destruct Available as[Idle|[answer ReturnedPhase]];
   [rewrite Idle|rewrite ReturnedPhase];eexists;reflexivity.
Qed.
End Semantics.
End Program.
End SourceParallelWorkerQueueMutexAvailability.
Print Assumptions SourceParallelWorkerQueueMutexAvailability.protocol_reachable.
Print Assumptions SourceParallelWorkerQueueMutexAvailability.wait_request.
Print Assumptions SourceParallelWorkerQueueMutexAvailability.wait_resources.
