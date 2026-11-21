(** Once-ready from actual overlapping cursor and counter calls. Cursor
    entitlement is derived from local range ownership; only the release
    and installation controller projection remains to be composed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceSchedulerCursorCallsite SourceSchedulerCallsiteState
 SourceSchedulerCallsiteInvariant SourceDependencyGraph SourceInstallDependencyCounts
 SourceSchedulerCountHistory SourceSchedulerCountReplies.
Unset Implicit Arguments.
Module SourceSchedulerCursorReady.
Module P:=SourceSchedulerCursorCallsite.
Module S:=SourceSchedulerCallsiteState.
Module I:=SourceSchedulerCallsiteInvariant.
Module G:=SourceDependencyGraph.
Module D:=SourceInstallDependencyCounts.
Module C:=SourceSchedulerCountHistory.
Module R:=SourceSchedulerCountReplies.
Theorem once hash base gate ds jobs target events out first second:
 P.Runs(length ds)target(P.initial(G.run hash base gate ds jobs)(D.value hash base gate ds target))events out->
 first<C.decrements events->second<C.decrements events->
 nth_error(R.answers events)first=Some true->nth_error(R.answers events)second=Some true->first=second.
Proof.
 intros Run First Second FirstRead SecondRead.
 destruct(P.projection _ _ _ _ _ Run(P.initialized _ _ _ _))as[Valid Trace].
 change(S.Runs target(S.initial(G.run hash base gate ds jobs)(D.value hash base gate ds target))events(P.scheduler out))in Trace.
 exact(I.once hash base gate ds jobs target events(P.scheduler out)first second Trace First Second FirstRead SecondRead).
Qed.
End SourceSchedulerCursorReady.
Print Assumptions SourceSchedulerCursorReady.once.
