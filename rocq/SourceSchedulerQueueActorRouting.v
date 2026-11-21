(** Actual scheduler/dependency routing may interleave with queue callers.
    These concrete operations leave the complete raw reference/mutex state
    unchanged, so every private queue continuation remains valid. Their
    worker/commit program placement is a separate enclosing correspondence. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorRebase SourceSchedulerActorQuiet
 SourceSchedulerRawDeferredState SourceSchedulerRawDeferredExecution SourceSchedulerRawDeferredInterleave
 SourceSchedulerGlobalSteps SourceSchedulerRoutedState SourceSchedulerReleaseRouting SourceDependencyGraph
 SourceSchedulerDeferredCallerState.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorRouting.
Section Payload.
Context(V:Type).
Definition replace s shared:=SourceSchedulerQueueActorState.mkState V shared(SourceSchedulerQueueActorState.actors V s).
Lemma replaced_caller who s shared:SourceSchedulerQueueActorState.caller V who(replace s shared)=SourceSchedulerQueueActorState.rebase V(SourceSchedulerQueueActorState.caller V who s)shared.
Proof. unfold SourceSchedulerQueueActorState.rebase,SourceSchedulerQueueActorState.caller;rewrite SourceSchedulerQueueActorState.local_at;reflexivity. Qed.
Theorem replaced hash base gate ds jobs s shared:
 SourceSchedulerRawDeferredExecution.Step V hash base gate ds jobs(SourceSchedulerQueueActorState.shared V s)shared->
 SourceSchedulerRawDeferredState.raw V shared=SourceSchedulerRawDeferredState.raw V(SourceSchedulerQueueActorState.shared V s)->
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs(replace s shared) /\ SourceSchedulerQueueActorState.Quiet V(replace s shared).
Proof.
 intros Run Same Valid Quiet.
 pose proof(SourceSchedulerRawDeferredExecution.one V hash base gate ds jobs _ _(SourceSchedulerQueueActorState.shared_valid V hash base gate ds jobs s Valid)Run)as Shared.
 assert(Phases:forall observer,SourceSchedulerQueueActorRebase.Phases V observer(SourceSchedulerDeferredCallerState.shared V(SourceSchedulerQueueActorState.caller V observer s))shared).
 { intro observer;rewrite SourceSchedulerQueueActorState.shared_caller;unfold SourceSchedulerQueueActorRebase.Phases;rewrite Same;split;reflexivity. }
 assert(Mutex:forall observer,SourceSchedulerQueueActorRebase.Acquiring V observer(SourceSchedulerDeferredCallerState.shared V(SourceSchedulerQueueActorState.caller V observer s))->SourceSchedulerQueueActorRebase.Acquiring V observer shared).
 { intro observer;rewrite SourceSchedulerQueueActorState.shared_caller;unfold SourceSchedulerQueueActorRebase.Acquiring;rewrite Same;exact(fun x=>x). }
 split;intro observer;rewrite replaced_caller.
 - eapply SourceSchedulerQueueActorRebase.valid;[exact Shared|exact(Phases observer)|exact(Mutex observer)|exact(Valid observer)].
 - eapply SourceSchedulerQueueActorRebase.quiet;[exact(Phases observer)|exact(Quiet observer)].
Qed.
Inductive Step hash base gate ds jobs:SourceSchedulerQueueActorState.State V->SourceSchedulerQueueActorState.State V->Prop:=
 |scheduler:forall s event receipt out destination,
   SourceSchedulerGlobalSteps.Step V(SourceDependencyGraph.run hash base gate ds jobs)(length ds)(SourceSchedulerRoutedState.scheduler V(SourceSchedulerRawDeferredState.routing V(SourceSchedulerQueueActorState.shared V s)))event receipt out->
   Step hash base gate ds jobs s(replace s(SourceSchedulerRawDeferredInterleave.route V(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerRoutedState.advance V(SourceSchedulerRawDeferredState.routing V(SourceSchedulerQueueActorState.shared V s))event receipt out destination)))
 |consume:forall s who,Step hash base gate ds jobs s(replace s(SourceSchedulerRawDeferredInterleave.route V(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerReleaseRouting.consume V who(SourceSchedulerRawDeferredState.routing V(SourceSchedulerQueueActorState.shared V s))))).
Theorem physical hash base gate ds jobs s out:Step hash base gate ds jobs s out->
 SourceSchedulerRawDeferredExecution.Step V hash base gate ds jobs(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerQueueActorState.shared V out).
Proof. intro Run;destruct Run;[eapply SourceSchedulerRawDeferredExecution.scheduler;exact H|apply SourceSchedulerRawDeferredExecution.consume]. Qed.
Theorem same_raw hash base gate ds jobs s out:Step hash base gate ds jobs s out->
 SourceSchedulerRawDeferredState.raw V(SourceSchedulerQueueActorState.shared V out)=SourceSchedulerRawDeferredState.raw V(SourceSchedulerQueueActorState.shared V s).
Proof. intro Run;destruct Run;reflexivity. Qed.
Theorem one hash base gate ds jobs s out:Step hash base gate ds jobs s out->
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out.
Proof.
 intro Run;pose proof(physical hash base gate ds jobs s out Run)as Actual;pose proof(same_raw hash base gate ds jobs s out Run)as Same.
 destruct Run;intros Valid Quiet;eapply replaced;[exact Actual|exact Same|exact Valid|exact Quiet|exact Actual|exact Same|exact Valid|exact Quiet].
Qed.
End Payload.
End SourceSchedulerQueueActorRouting.
Print Assumptions SourceSchedulerQueueActorRouting.one.
