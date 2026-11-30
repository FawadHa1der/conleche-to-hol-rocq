(** Couple source worker record control to the real shared scheduler.
    Every worker-control reference operation has a constructive shared
    execution; queue/cursor/counter steps that frame records may interleave.
    The NextReady availability conclusion is derived from initialized
    source call control, not supplied as a per-iteration premise. Full
    nextReady/release control-trace lowering remains an enclosing step. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerWorkerRecordControl SourceSchedulerWorkerRecordProjection SourceSchedulerWorkerControl
 SourceInstallCallerControl SourceSchedulerQueueActorRecordTrace SourceSchedulerQueueActorRecordReady
 SourceSchedulerQueueActorPublicationStep SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorState
 SourceSchedulerQueueActorCounterTicks SourceSchedulerGlobalState SourceDependencyGraph SourceDeferredCallerProgram
 SourceSchedulerRawRecordTrace SourceSchedulerRawDeferredState SourceSchedulerRoutedState SourceSchedulerGlobalReady
 SourceInstallPublicationArray SourceSchedulerNextReadyControl.
Unset Implicit Arguments.
Module SourceSchedulerWorkerSharedRecords.
Section Program.
Context(T V:Type)(workers:nat->bool).
Variables(hash:Syntax.Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate:nat)(ds:list Syntax.Declaration)(jobs:nat).
Record State:=mkState{shared:SourceSchedulerQueueActorState.State V;worker:SourceSchedulerWorkerRecordControl.State T V}.
Definition refs s:=SourceSchedulerWorkerRecordProjection.refs T V(worker s).
Definition Aligned s:=refs s=SourceSchedulerQueueActorRecordTrace.records V(shared s).
Definition Valid s:=SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs(shared s) /\
 SourceSchedulerWorkerRecordControl.Valid T V workers(worker s) /\ Aligned s.
Definition initial controls:=mkState(SourceSchedulerQueueActorState.initial V hash base gate ds jobs(fun _=>SourceDeferredCallerProgram.Return None))
 (SourceSchedulerWorkerRecordControl.initial T V(length ds)controls).
Theorem initialized controls:Valid(initial controls).
Proof.
 split;[apply SourceSchedulerQueueActorAmbientExecution.initialized;intro;constructor|split;[apply SourceSchedulerWorkerRecordControl.initialized|]].
 change(SourceInstallPublicationArray.initial V(length ds)=SourceInstallPublicationArray.initial V(length(SourceDependencyGraph.run hash base gate ds jobs))).
 rewrite SourceDependencyGraph.size;reflexivity.
Qed.
Inductive Step:State->State->Prop:=
 |local:forall s next,SourceSchedulerWorkerRecordControl.Step T V workers(length ds)(worker s)next->
   SourceSchedulerWorkerRecordProjection.refs T V next=refs s->Step s(mkState(shared s)next)
 |record:forall s out next,SourceSchedulerWorkerRecordControl.Step T V workers(length ds)(worker s)next->
   SourceSchedulerQueueActorAmbientExecution.Step V hash base gate ds jobs(shared s)out->
   SourceSchedulerWorkerRecordProjection.refs T V next=SourceSchedulerQueueActorRecordTrace.records V out->Step s(mkState out next)
 |ambient:forall s out,SourceSchedulerQueueActorAmbientExecution.Step V hash base gate ds jobs(shared s)out->
   SourceSchedulerQueueActorRecordTrace.records V out=SourceSchedulerQueueActorRecordTrace.records V(shared s)->Step s(mkState out(worker s)).
Theorem one s out:Step s out->Valid s->Valid out.
Proof.
 intro Run;destruct Run as[s next Control Frame|s out next Control Actual Match|s out Actual Frame];intros[Before[ControlBefore AlignedBefore]];split.
 - exact Before.
 - split;[eapply SourceSchedulerWorkerRecordControl.one;[exact Control|exact ControlBefore]|unfold Aligned,refs;cbn[worker shared];rewrite Frame;exact AlignedBefore].
 - eapply SourceSchedulerQueueActorAmbientExecution.one;[exact Actual|exact Before].
 - split;[eapply SourceSchedulerWorkerRecordControl.one;[exact Control|exact ControlBefore]|exact Match].
 - eapply SourceSchedulerQueueActorAmbientExecution.one;[exact Actual|exact Before].
 - split;[exact ControlBefore|unfold Aligned,refs;cbn[worker shared];rewrite Frame;exact AlignedBefore].
Qed.
Theorem lift s next:Valid s->SourceSchedulerWorkerRecordControl.Step T V workers(length ds)(worker s)next->exists out,
 Step s out /\ worker out=next.
Proof.
 intros Before Control;destruct(SourceSchedulerWorkerRecordProjection.one T V workers(length ds)(worker s)next Control)as[Same|(event & Actual)].
 - exists(mkState(shared s)next);split;[apply local;assumption|reflexivity].
 - destruct Before as[SharedValid[WorkerValid Match]].
   assert(RecordStep:SourceInstallPublicationArray.Step V(SourceSchedulerQueueActorRecordTrace.records V(shared s))event(SourceSchedulerWorkerRecordProjection.refs T V next)).
   { rewrite<-Match;exact Actual. }
   destruct event as[key event].
   destruct(SourceSchedulerQueueActorPublicationStep.complete V hash base gate ds jobs(shared s)key event
     (SourceSchedulerWorkerRecordProjection.refs T V next)(proj1 SharedValid)RecordStep)
   as(out & Executed & Records & Cursor & Stable).
   exists(mkState out next);split;[eapply record;[exact Control|apply SourceSchedulerQueueActorAmbientExecution.primitive;exact Executed|symmetry;exact Records]|reflexivity].
Qed.
Inductive Runs:State->State->Prop:=done:forall s,Runs s s|more:forall s mid out,Step s mid->Runs mid out->Runs s out.
Theorem history s out:Runs s out->Valid s->Valid out.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply one;eassumption]. Qed.
Theorem lift_history before after:SourceSchedulerWorkerRecordControl.Runs T V workers(length ds)before after->forall s,
 worker s=before->Valid s->exists out,Runs s out /\ worker out=after.
Proof.
 intro Run;induction Run as[before|before mid after First Rest IH];intros s Equal Before.
 - exists s;split;[constructor|exact Equal].
 - assert(Control:SourceSchedulerWorkerRecordControl.Step T V workers(length ds)(worker s)mid)by(rewrite Equal;exact First).
   destruct(lift s mid Before Control)as(next & One & Next).
   destruct(IH next Next(one s next One Before))as(out & Tail & Last).
   exists out;split;[eapply more;[exact One|exact Tail]|exact Last].
Qed.
Theorem next_ready controls out who next:Runs(initial controls)out->workers who=true->
 SourceSchedulerWorkerControl.phase T(SourceSchedulerWorkerRecordControl.controls T V(worker out)who)=SourceSchedulerWorkerControl.NextReady next->
 SourceSchedulerQueueActorRecordReady.Ready V who(shared out).
Proof.
 intros Run Worker Phase;destruct(history _ _ Run(initialized controls))as[SharedValid[[CallsValid Busy]Match]].
 intros key cell At.
 assert(Free:SourceInstallCallerControl.pending V(SourceSchedulerWorkerRecordControl.calls T V(worker out))who=None).
 { destruct(SourceInstallCallerControl.pending V(SourceSchedulerWorkerRecordControl.calls T V(worker out))who)as[index|]eqn:Pending;[|reflexivity].
   destruct(Busy who index Worker Pending)as[AtPhase|AtPhase];rewrite Phase in AtPhase;discriminate. }
 apply(CallsValid who key cell);[change(nth_error(refs out)key=Some cell);rewrite Match;exact At|rewrite Free;discriminate].
Qed.
End Program.
End SourceSchedulerWorkerSharedRecords.
Print Assumptions SourceSchedulerWorkerSharedRecords.lift.
Print Assumptions SourceSchedulerWorkerSharedRecords.lift_history.
Print Assumptions SourceSchedulerWorkerSharedRecords.next_ready.
