(** Source-only local queue/count slice; not compiled or kernel accepted.
    Successful ticks identify an actual pending caller. Real acquisition
    derives transaction exclusion, and protected state excludes count writers.
    A count refresh preserves any held-read phase, not just PendingRead.
    Foreign request preservation requires its actual Returned queue local.
    These physical lemmas do not authorize arbitrary refined worker steps,
    prove the sixteen-rule global invariant, or assert initialized endpoints. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerQueueActorHeldReadPhases
 SourceSchedulerQueueActorHeldReadValue SourceSchedulerQueueActorState
 SourceSchedulerQueueActorExecution SourceSchedulerQueueActorCountTicks
 SourceSchedulerQueueActorCallerProtocol SourceSchedulerQueueActorActiveProtocol
 SourceSchedulerQueueActorIdleMutex SourceSchedulerIdleMutexActions
 SourceSchedulerIdleMutexFacts SourceSchedulerMutex SourceSchedulerMutexCallerFrames
 SourceSchedulerActorQuiet SourceSchedulerCallerQuiet SourceSchedulerDeferredCallerState
 SourceSchedulerCountReadCaller SourceSchedulerCountModifyCaller SourceDeferredCallerProgram
 SourceSchedulerRawDeferredState SourceSchedulerRawDeferredInterleave
 SourceSchedulerDeferredLock SourceSchedulerDeferredActions SourceSchedulerReadFramedProgress
 SourceDeferredConcurrentRefs SourceDeferredCriticalStages SourceDeferredStageCallbacks
 SourceDeferredMutexProjection SourceDeferredCountAwait SourceDeferredTreeAwait
 SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefAwait SourceTypedRefQuiet
 SourceTypedRefSingleWriter SourceTypedRefReadOnlyValue SourceTypedRefReplyEvent
 SourceTypedRefThreadFrames.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorHeldReadInterference.
Module Q:=SourceSchedulerQueueActorState.
Module X:=SourceSchedulerQueueActorExecution.
Module L:=SourceSchedulerQueueActorHeldReadPhases.
Module V:=SourceSchedulerQueueActorHeldReadValue.
Module CT:=SourceSchedulerQueueActorCountTicks.
Module CP:=SourceSchedulerQueueActorCallerProtocol.
Module AP:=SourceSchedulerQueueActorActiveProtocol.
Module IM:=SourceSchedulerQueueActorIdleMutex.
Module IA:=SourceSchedulerIdleMutexActions.
Module MF:=SourceSchedulerIdleMutexFacts.
Module M:=SourceSchedulerMutex.
Module AQ:=SourceSchedulerActorQuiet.
Module CQ:=SourceSchedulerCallerQuiet.
Module CR:=SourceSchedulerCountReadCaller.
Module CM:=SourceSchedulerCountModifyCaller.
Module DP:=SourceDeferredCallerProgram.
Module Raw:=SourceSchedulerRawDeferredState.
Module N:=SourceDeferredConcurrentRefs.
Module K:=SourceSchedulerDeferredLock.
Module T:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module AW:=SourceTypedRefAwait.
Module QR:=SourceTypedRefQuiet.
Module SW:=SourceTypedRefSingleWriter.
Module RV:=SourceTypedRefReadOnlyValue.

Section Payload.
Context(Payload:Type).

(** The coarse outer CountPending PC is not used to invent a pending local.
    Every other local makes this actor's actual count reference quiet. *)
Theorem tick_pending q ticker raw event:
 Q.Quiet Payload q->T.tick ticker(L.ref Payload q)=Some(raw,event)->
 (exists next,Q.actors Payload q ticker=Q.Reading(CR.Pending next)) \/
 (exists op next,Q.actors Payload q ticker=Q.Counting(CM.Pending op next)).
Proof.
 intros Quiet Tick;pose proof(proj2(Quiet ticker))as CountQuiet.
 unfold Q.caller in CountQuiet.
 destruct(Q.actors Payload q ticker)as[body|read|tree|modify|locking]eqn:At;
 cbn[Q.assemble AQ.CountReady]in CountQuiet.
 all:try solve[
  change(QR.Quiet nat unit(T.threads(L.ref Payload q)ticker))in CountQuiet;
  rewrite(QR.no_tick nat unit _ ticker CountQuiet)in Tick;discriminate].
 - destruct read as[body|next];cbn[CQ.Read]in CountQuiet.
   + change(QR.Quiet nat unit(T.threads(L.ref Payload q)ticker))in CountQuiet.
     rewrite(QR.no_tick nat unit _ ticker CountQuiet)in Tick;discriminate.
   + left;exists next;reflexivity.
 - destruct modify as[body|op next];cbn[CQ.Count]in CountQuiet.
   + change(QR.Quiet nat unit(T.threads(L.ref Payload q)ticker))in CountQuiet.
     rewrite(QR.no_tick nat unit _ ticker CountQuiet)in Tick;discriminate.
   + right;exists op,next;reflexivity.
Qed.

Theorem tick_request_fit hash base gate ds jobs q ticker raw event:
 Q.Valid Payload hash base gate ds jobs q->Q.Quiet Payload q->
 T.tick ticker(L.ref Payload q)=Some(raw,event)->
 (exists next,Q.actors Payload q ticker=Q.Reading(CR.Pending next) /\
  AW.Fits nat unit(AW.Get nat unit)(T.threads(L.ref Payload q)ticker)) \/
 (exists op next,Q.actors Payload q ticker=Q.Counting(CM.Pending op next) /\
  AW.Fits nat unit(AW.Modify nat unit(CM.callback op))(T.threads(L.ref Payload q)ticker)).
Proof.
 intros Good Quiet Tick;destruct(tick_pending q ticker raw event Quiet Tick)
 as[[next At]|[op[next At]]];pose proof(Good ticker)as Caller;
 unfold Q.caller in Caller;rewrite At in Caller.
 - left;exists next;split;[exact At|exact(proj2 Caller)].
 - right;exists op,next;split;[exact At|exact(proj2 Caller)].
Qed.

(** No unowned-mutex, inactive-transaction, or zero-count premise is added.
    The actual successful primitive supplies the first two facts. *)
Theorem acquired_resources hash base gate ds jobs q actor acquired:
 Q.Valid Payload hash base gate ds jobs q->
 M.acquire actor(L.mutex Payload q)=Some acquired->
 M.owner(L.mutex Payload q)=None /\ M.owner acquired=Some actor /\
 M.threads acquired actor=M.Held /\
 K.active(N.control(X.raw Payload q))=None /\
 Raw.transaction Payload(Q.shared Payload q)=None /\
 K.active(N.control(X.raw Payload(IM.apply_mutex Payload q acquired)))=None /\
 Raw.transaction Payload(Q.shared Payload(IM.apply_mutex Payload q acquired))=None.
Proof.
 intros Good Acquire.
 destruct(MF.acquired actor(L.mutex Payload q)acquired Acquire)as[Free[Owner Held]].
 destruct(MF.before_acquire Payload hash base gate ds jobs(Q.shared Payload q)actor acquired
  (Q.shared_valid Payload hash base gate ds jobs q Good)Acquire)as[Inactive NoTxn].
 repeat split;assumption.
Qed.

Theorem protected_count hash base gate ds jobs q:
 Q.Valid Payload hash base gate ds jobs q->K.active(N.control(X.raw Payload q))=None->
 SW.Safe nat unit None(L.ref Payload q) /\ T.Good(V.value Payload q)(L.ref Payload q).
Proof.
 intros Good Inactive.
 destruct(Q.shared_valid Payload hash base gate ds jobs q Good)as[Routing[Shared Related]].
 destruct Shared as[Control[Tree[Count[TreeSafe CountSafe]]]].
 unfold SourceDeferredStageCallbacks.count_permit in CountSafe.
 unfold X.raw in Inactive;rewrite Inactive in CountSafe.
 split;[exact CountSafe|exact Count].
Qed.

Lemma no_modify_tick q ticker callback raw event:
 SW.Safe nat unit None(L.ref Payload q)->
 AW.Fits nat unit(AW.Modify nat unit callback)(T.threads(L.ref Payload q)ticker)->
 T.tick ticker(L.ref Payload q)=Some(raw,event)->False.
Proof.
 intros Safe Fit Tick;pose proof(Safe ticker)as Allowed;unfold T.tick in Tick.
 destruct(T.threads(L.ref Payload q)ticker)as[| |f|held copied|f held|reply|next];
 cbn[SW.SafePhase AW.Fits]in Allowed,Fit;try contradiction;discriminate.
Qed.

Theorem protected_tick_get hash base gate ds jobs q ticker raw event:
 Q.Valid Payload hash base gate ds jobs q->Q.Quiet Payload q->
 K.active(N.control(X.raw Payload q))=None->T.tick ticker(L.ref Payload q)=Some(raw,event)->
 exists next,Q.actors Payload q ticker=Q.Reading(CR.Pending next) /\
 AW.Fits nat unit(AW.Get nat unit)(T.threads(L.ref Payload q)ticker).
Proof.
 intros Good Quiet Inactive Tick.
 destruct(tick_request_fit hash base gate ds jobs q ticker raw event Good Quiet Tick)
 as[[next[At Fit]]|[op[next[At Fit]]]].
 - exists next;split;assumption.
 - exfalso;eapply no_modify_tick;[exact(proj1(protected_count hash base gate ds jobs q Good Inactive))|exact Fit|exact Tick].
Qed.

(** These frames require an actual observe_count result. They are independent
    of a selected reader's phase, and are not an L.Step assertion. *)
Theorem refresh_frames q raw event next:
 N.observe_count(X.raw Payload q)raw event=Some next->
 CT.Locals Payload q(X.refresh Payload q next) /\
 SourceSchedulerReadFramedProgress.Stable Payload
  (Q.shared Payload q)(Q.shared Payload(X.refresh Payload q next)) /\
 L.ref Payload(X.refresh Payload q next)=raw.
Proof.
 intro Observe;split;[intro;reflexivity|split].
 - split;[exact(SourceDeferredMutexProjection.count_observed _ raw event next Observe)|].
   split;[reflexivity|split;[reflexivity|exact(SourceDeferredTreeAwait.observed_count _ raw event next Observe)]].
 - exact(SourceDeferredCountAwait.observed_count _ raw event next Observe).
Qed.

Theorem refresh_control hash base gate ds jobs reader q phase ticker raw event next:
 L.Invariant Payload reader hash base gate ds jobs(L.mkState Payload q phase)->
 T.tick ticker(L.ref Payload q)=Some(raw,event)->
 N.observe_count(X.raw Payload q)raw event=Some next->
 N.control next=N.control(X.raw Payload q).
Proof.
 intros Before Tick Observe.
 exact(V.observed_control(X.raw Payload q)raw event next(V.value Payload q)
  (V.read_event Payload reader hash base gate ds jobs(L.mkState Payload q phase)ticker raw event Before Tick)Observe).
Qed.

Theorem refresh_value hash base gate ds jobs reader q phase ticker raw event next:
 L.Invariant Payload reader hash base gate ds jobs(L.mkState Payload q phase)->
 T.tick ticker(L.ref Payload q)=Some(raw,event)->
 N.observe_count(X.raw Payload q)raw event=Some next->
 V.value Payload(X.refresh Payload q next)=V.value Payload q.
Proof.
 intros Before Tick Observe;unfold V.value,CT.value.
 change(SourceDeferredCriticalStages.count(K.queue(N.control next))=
  SourceDeferredCriticalStages.count(K.queue(N.control(X.raw Payload q)))).
 rewrite(refresh_control hash base gate ds jobs reader q phase ticker raw event next Before Tick Observe);reflexivity.
Qed.

Theorem refresh_invariant hash base gate ds jobs reader q phase ticker raw event next:
 L.Invariant Payload reader hash base gate ds jobs(L.mkState Payload q phase)->
 T.tick ticker(L.ref Payload q)=Some(raw,event)->
 N.observe_count(X.raw Payload q)raw event=Some next->
 L.Invariant Payload reader hash base gate ds jobs(L.mkState Payload(X.refresh Payload q next)phase).
Proof.
 unfold L.Invariant;cbn[L.runtime].
 intros[Good[Quiet[Held[NoTxn[At Others]]]]]Tick Observe.
 destruct(X.count_refresh Payload hash base gate ds jobs q ticker raw event next Good Quiet Tick Observe)as[After Ready].
 destruct(refresh_frames q raw event next Observe)as[Locals[[Mutex[Route[Transaction Tree]]]Reference]].
 split;[exact After|split;[exact Ready|split]].
 - unfold L.Held,L.mutex in *;rewrite Mutex;exact Held.
 - split;[rewrite Transaction;exact NoTxn|split;[exact At|]].
   intros observer Different Active;eapply CP.count_refresh;[exact Observe|exact(Others observer Different Active)].
Qed.

Theorem refresh_coherent hash base gate ds jobs reader q phase ticker raw event next:
 L.Invariant Payload reader hash base gate ds jobs(L.mkState Payload q phase)->
 V.Coherent Payload reader(L.mkState Payload q phase)->
 T.tick ticker(L.ref Payload q)=Some(raw,event)->
 N.observe_count(X.raw Payload q)raw event=Some next->
 V.Coherent Payload reader(L.mkState Payload(X.refresh Payload q next)phase).
Proof.
 intros Before Consistent Tick Observe.
 pose proof(refresh_value hash base gate ds jobs reader q phase ticker raw event next Before Tick Observe)as ValueFrame.
 pose proof(V.read_event Payload reader hash base gate ds jobs(L.mkState Payload q phase)ticker raw event Before Tick)as Pure.
 pose proof(proj2(proj2(refresh_frames q raw event next Observe)))as Reference.
 destruct phase;cbn[V.Coherent L.phase L.runtime]in Consistent|-*;try exact I;
 try solve[rewrite ValueFrame;exact Consistent].
 intros answer Reply;rewrite Reference in Reply;rewrite ValueFrame.
 destruct(SourceTypedRefReplyEvent.tick nat unit(L.ref Payload q)ticker raw event reader answer Tick Reply)
 as[Old|[Read|[written Swap]]].
 - exact(Consistent answer Old).
 - rewrite Read in Pure;exact Pure.
 - rewrite Swap in Pure;contradiction.
Qed.

(** Coherent is a logical value relation. Actual retained reply equality at
    Resume/Done is a separate fact; it is derived at the genuine resume. *)
Definition Retained reader(s:L.State Payload):Prop:=match L.phase Payload s with
 |L.ResumeRead value|L.DoneRead value=>
  T.threads(L.ref Payload(L.runtime Payload s))reader=T.Returned(inl value)
 |_=>True end.

Theorem invocation_clears q reader raw:
 H.invoke nat unit reader H.Get(L.ref Payload q)=Some raw->
 forall answer,T.threads raw reader<>T.Returned(inl answer).
Proof.
 intros Invoke answer;rewrite(SourceTypedRefThreadFrames.invoke_owner nat unit(L.ref Payload q)reader H.Get raw Invoke);discriminate.
Qed.

Theorem retained_one reader before after:
 L.Step Payload reader before after->Retained reader before->Retained reader after.
Proof.
 intro Run;destruct Run as[q At|q raw At Invoke|q ticker raw event out At Tick Observe|q value At Reply|q value At];
 intro Before;cbn[Retained L.phase L.runtime]in Before|-*;try exact I.
 - exact Reply.
 - exact Before.
Qed.

Lemma refresh_reply q ticker raw event next reader answer:
 T.tick ticker(L.ref Payload q)=Some(raw,event)->
 N.observe_count(X.raw Payload q)raw event=Some next->
 T.threads(L.ref Payload q)reader=T.Returned(inl answer)->
 T.threads(L.ref Payload(X.refresh Payload q next))reader=T.Returned(inl answer).
Proof.
 intros Tick Observe Reply;rewrite(proj2(proj2(refresh_frames q raw event next Observe))).
 destruct(Nat.eq_dec reader ticker)as[Same|Different].
 - subst ticker;rewrite(SourceTypedRefThreadFrames.returned nat unit(L.ref Payload q)reader(inl answer)Reply)in Tick;discriminate.
 - rewrite(SourceTypedRefThreadFrames.tick_other nat unit(L.ref Payload q)ticker raw event Tick reader Different);exact Reply.
Qed.

Theorem refresh_retained reader q phase ticker raw event next:
 Retained reader(L.mkState Payload q phase)->T.tick ticker(L.ref Payload q)=Some(raw,event)->
 N.observe_count(X.raw Payload q)raw event=Some next->
 Retained reader(L.mkState Payload(X.refresh Payload q next)phase).
Proof.
 intros Before Tick Observe;destruct phase;cbn[Retained L.phase L.runtime]in Before|-*;try exact I.
 all: (eapply refresh_reply;[exact Tick|exact Observe|exact Before]).
Qed.

Theorem held_read_one hash base gate ds jobs reader before after:
 L.Step Payload reader before after->L.Invariant Payload reader hash base gate ds jobs before->
 V.Coherent Payload reader before->Retained reader before->
 L.Invariant Payload reader hash base gate ds jobs after /\
 V.Coherent Payload reader after /\ Retained reader after.
Proof.
 intros Actual Before Coherent Reply;split;[eapply L.one;[exact Actual|exact Before]|split].
 - eapply V.coherent_one;[exact Actual|exact Before|exact Coherent].
 - eapply retained_one;[exact Actual|exact Reply].
Qed.

Theorem held_refresh hash base gate ds jobs reader q phase ticker raw event next:
 L.Invariant Payload reader hash base gate ds jobs(L.mkState Payload q phase)->
 V.Coherent Payload reader(L.mkState Payload q phase)->Retained reader(L.mkState Payload q phase)->
 T.tick ticker(L.ref Payload q)=Some(raw,event)->N.observe_count(X.raw Payload q)raw event=Some next->
 L.Invariant Payload reader hash base gate ds jobs(L.mkState Payload(X.refresh Payload q next)phase) /\
 V.Coherent Payload reader(L.mkState Payload(X.refresh Payload q next)phase) /\
 Retained reader(L.mkState Payload(X.refresh Payload q next)phase) /\
 V.value Payload(X.refresh Payload q next)=V.value Payload q /\
 N.control next=N.control(X.raw Payload q).
Proof.
 intros Before Coherent Reply Tick Observe;split.
 - eapply refresh_invariant;[exact Before|exact Tick|exact Observe].
 - split;[eapply refresh_coherent;[exact Before|exact Coherent|exact Tick|exact Observe]|split].
   + eapply refresh_retained;[exact Reply|exact Tick|exact Observe].
   + split;[eapply refresh_value|eapply refresh_control];[exact Before|exact Tick|exact Observe|exact Before|exact Tick|exact Observe].
Qed.

(** The requester's Returned local is essential. A successful raw begin at
    an active Ready(Lock ...) local alone need not preserve its CP.Valid. *)
Theorem foreign_request_invariant hash base gate ds jobs reader q phase requester previous requested:
 L.Invariant Payload reader hash base gate ds jobs(L.mkState Payload q phase)->
 requester<>reader->Q.actors Payload q requester=Q.Ready(DP.Return previous)->
 M.begin requester(L.mutex Payload q)=Some requested->
 L.Invariant Payload reader hash base gate ds jobs(L.mkState Payload(IM.apply_mutex Payload q requested)phase).
Proof.
 intros[Good[Quiet[Held[NoTxn[At Others]]]]]Different Returned Request.
 destruct(IM.preserved Payload IA.Request requester q requested previous hash base gate ds jobs
  Good Quiet Returned I Request)as[After Ready].
 split;[exact After|split;[exact Ready|split]].
 - change(M.threads requested reader=M.Held).
   rewrite(SourceSchedulerMutexCallerFrames.requested(L.mutex Payload q)requester requested Request reader ltac:(congruence));exact Held.
 - split;[exact NoTxn|split;[exact At|]].
   intros observer NotReader Active.
   change(AP.Active(Q.actors Payload q observer))in Active.
   destruct(Nat.eq_dec observer requester)as[Same|NotRequester].
   + subst observer;rewrite Returned in Active;contradiction.
   + eapply IM.other_protocol with(operation:=IA.Request)(who:=requester);
      [exact NotRequester|exact Request|exact(Others observer NotReader Active)].
Qed.

Lemma mutex_coherent reader q phase mutex:
 V.Coherent Payload reader(L.mkState Payload q phase)->
 V.Coherent Payload reader(L.mkState Payload(IM.apply_mutex Payload q mutex)phase).
Proof. intro Before;destruct phase;exact Before. Qed.

Lemma mutex_retained reader q phase mutex:
 Retained reader(L.mkState Payload q phase)->
 Retained reader(L.mkState Payload(IM.apply_mutex Payload q mutex)phase).
Proof. intro Before;destruct phase;exact Before. Qed.

Theorem held_foreign_request hash base gate ds jobs reader q phase requester previous requested:
 L.Invariant Payload reader hash base gate ds jobs(L.mkState Payload q phase)->
 V.Coherent Payload reader(L.mkState Payload q phase)->Retained reader(L.mkState Payload q phase)->
 requester<>reader->Q.actors Payload q requester=Q.Ready(DP.Return previous)->
 M.begin requester(L.mutex Payload q)=Some requested->
 L.Invariant Payload reader hash base gate ds jobs(L.mkState Payload(IM.apply_mutex Payload q requested)phase) /\
 V.Coherent Payload reader(L.mkState Payload(IM.apply_mutex Payload q requested)phase) /\
 Retained reader(L.mkState Payload(IM.apply_mutex Payload q requested)phase) /\
 (forall observer,Q.actors Payload(IM.apply_mutex Payload q requested)observer=Q.actors Payload q observer) /\
 L.ref Payload(IM.apply_mutex Payload q requested)=L.ref Payload q /\
 V.value Payload(IM.apply_mutex Payload q requested)=V.value Payload q /\
 Raw.transaction Payload(Q.shared Payload(IM.apply_mutex Payload q requested))=Raw.transaction Payload(Q.shared Payload q).
Proof.
 intros Before Coherent Reply Different Returned Request;split.
 - eapply foreign_request_invariant;[exact Before|exact Different|exact Returned|exact Request].
 - split;[apply mutex_coherent;exact Coherent|split;[apply mutex_retained;exact Reply|]].
   split;[intro;reflexivity|repeat split;reflexivity].
Qed.
End Payload.
End SourceSchedulerQueueActorHeldReadInterference.
Print Assumptions SourceSchedulerQueueActorHeldReadInterference.tick_request_fit.
Print Assumptions SourceSchedulerQueueActorHeldReadInterference.acquired_resources.
Print Assumptions SourceSchedulerQueueActorHeldReadInterference.protected_tick_get.
Print Assumptions SourceSchedulerQueueActorHeldReadInterference.held_refresh.
Print Assumptions SourceSchedulerQueueActorHeldReadInterference.held_foreign_request.
