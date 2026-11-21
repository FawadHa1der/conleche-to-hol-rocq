(** Interleaved shared scheduler and source queue-routing operations.
    All local buffer, continuation and deferred-tree branches preserve
    ready-origin ownership and exact deferred tree/count agreement. The
    caller program-counter and mutex/CV refinement is a separate layer. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceSchedulerRoutedState SourceSchedulerRoutedQueue SourceSchedulerReleaseRouting
 SourceSchedulerGlobalSteps SourceSchedulerGlobalReady SourceSchedulerReadyRecords SourceDependencyGraph
 SourceDeferredRefCalls SourceDeferredTreeValues SourceTreeCore.
Unset Implicit Arguments.
Module SourceSchedulerRoutedExecution.
Section Payload.
Context(V:Type).
Inductive Step rows n:SourceSchedulerRoutedState.State V->SourceSchedulerRoutedState.State V->Prop:=
 |scheduler:forall s event receipt out destination,SourceSchedulerGlobalSteps.Step V rows n(SourceSchedulerRoutedState.scheduler V s)event receipt out->
   Step rows n s(SourceSchedulerRoutedState.advance V s event receipt out destination)
 |release:forall s caller owner out first,SourceSchedulerReleaseRouting.finish V caller owner s=Some(out,first)->Step rows n s out
 |defer:forall s caller owner out,SourceSchedulerReleaseRouting.defer V caller owner s=Some out->Step rows n s out
 |consume:forall s owner,Step rows n s(SourceSchedulerReleaseRouting.consume V owner s)
 |pop:forall s caller out answer,SourceSchedulerRoutedQueue.pop V caller s=Some(out,answer)->Step rows n s out.
Inductive Runs rows n:SourceSchedulerRoutedState.State V->SourceSchedulerRoutedState.State V->Prop:=
 |done:forall s,Runs rows n s s
 |more:forall s mid out,Step rows n s mid->Runs rows n mid out->Runs rows n s out.
Theorem one hash base gate ds jobs s out:SourceSchedulerRoutedState.Valid V hash base gate ds jobs s->
 Step(SourceDependencyGraph.run hash base gate ds jobs)(length ds)s out->SourceSchedulerRoutedState.Valid V hash base gate ds jobs out.
Proof.
 intros Before Run;destruct Run as[s event receipt out destination One|s caller owner out first Finish|
 s caller owner out Defer|s owner|s caller out answer Pop].
 - eapply SourceSchedulerRoutedState.advanced;[exact Before|exact One].
 - destruct(SourceSchedulerReleaseRouting.finished V hash base gate ds jobs caller owner s Before)as[next[Actual[Valid _]]].
   rewrite Finish in Actual;injection Actual as Equal Reply;subst next;exact Valid.
 - assert(Layout:exists key,SourceSchedulerRoutedState.buffers V s owner=cons key nil).
   {unfold SourceSchedulerReleaseRouting.defer in Defer;destruct(SourceSchedulerRoutedState.buffers V s owner)as[|key rest]eqn:At;[discriminate|].
    destruct rest;[exists key;reflexivity|discriminate]. }
   destruct Layout as[key Local];destruct(SourceSchedulerReleaseRouting.deferred V hash base gate ds jobs caller owner s key Before Local)as[next[Actual[Valid _]]].
   rewrite Defer in Actual;injection Actual as Equal;subst next;exact Valid.
 - apply SourceSchedulerReleaseRouting.consumed;exact Before.
 - destruct(SourceSchedulerRoutedQueue.popped V hash base gate ds jobs caller s Before)as[next[Actual[Valid _]]].
   rewrite Pop in Actual;injection Actual as Equal Reply;subst next;exact Valid.
Qed.
Theorem preserved hash base gate ds jobs s out:Runs(SourceDependencyGraph.run hash base gate ds jobs)(length ds)s out->
 SourceSchedulerRoutedState.Valid V hash base gate ds jobs s->SourceSchedulerRoutedState.Valid V hash base gate ds jobs out.
Proof.
 intro Run;induction Run as[s|s mid out First Rest IH];intro Before;[exact Before|].
 apply IH;eapply one;[exact Before|exact First].
Qed.
Theorem initialized hash base gate ds jobs out:
 Runs(SourceDependencyGraph.run hash base gate ds jobs)(length ds)(SourceSchedulerRoutedState.initial V hash base gate ds jobs)out->
 NoDup(SourceSchedulerRoutedState.queued V out) /\ SourceDeferredRefCalls.Ready(SourceSchedulerRoutedState.tree V out)(SourceTreeCore.size(SourceSchedulerRoutedState.tree V out))(SourceSchedulerRoutedState.refs V out).
Proof.
 intro Run;pose proof(preserved hash base gate ds jobs _ _ Run(SourceSchedulerRoutedState.initialized V hash base gate ds jobs))as Valid.
 split;[eapply SourceSchedulerRoutedQueue.enqueue_unique;exact Valid|eapply SourceSchedulerRoutedQueue.size_agreement;exact Valid].
Qed.
End Payload.
End SourceSchedulerRoutedExecution.
Print Assumptions SourceSchedulerRoutedExecution.initialized.
