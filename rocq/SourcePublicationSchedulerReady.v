(** Once-ready for the combined source publication, active dependency
    release, worker-local cursor and overlapping reference transitions. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourcePublicationScheduler SourceSchedulerCursorCallsite
 SourceSchedulerCursorReady SourceDependencyGraph SourceInstallDependencyCounts
 SourceSchedulerCountHistory SourceSchedulerCountReplies.
Unset Implicit Arguments.
Module SourcePublicationSchedulerReady.
Theorem once(V:Type)hash base gate ds jobs target events out first second:
 SourcePublicationScheduler.Runs V(SourceDependencyGraph.run hash base gate ds jobs)(length ds)target
  (SourcePublicationScheduler.initial V(SourceDependencyGraph.run hash base gate ds jobs)
   (SourceInstallDependencyCounts.value hash base gate ds target))events out->
 first<SourceSchedulerCountHistory.decrements events->second<SourceSchedulerCountHistory.decrements events->
 nth_error(SourceSchedulerCountReplies.answers events)first=Some true->
 nth_error(SourceSchedulerCountReplies.answers events)second=Some true->first=second.
Proof.
 intros Run First Second FirstRead SecondRead.
 destruct(SourcePublicationScheduler.projection V _ _ _ _ _ _ Run
  (SourcePublicationScheduler.initialized V _ _))as[Valid Trace].
 change(SourceSchedulerCursorCallsite.Runs(length ds)target
  (SourceSchedulerCursorCallsite.initial(SourceDependencyGraph.run hash base gate ds jobs)
   (SourceInstallDependencyCounts.value hash base gate ds target))events(SourcePublicationScheduler.counts V out))in Trace.
 exact(SourceSchedulerCursorReady.once hash base gate ds jobs target events(SourcePublicationScheduler.counts V out)
  first second Trace First Second FirstRead SecondRead).
Qed.
End SourcePublicationSchedulerReady.
Print Assumptions SourcePublicationSchedulerReady.once.
