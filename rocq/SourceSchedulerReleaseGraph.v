(** The actual computed dependents graph supplies the distinct rows for
    interleaved release traversal. No caller-supplied row uniqueness is
    needed at this source initialization boundary. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceDependencyGraph SourceSchedulerReleaseLedger
 SourceSchedulerReleaseTraversal SourceArrayReadRange SourceInstallDependencyCounts.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerReleaseGraph.
Module G:=SourceDependencyGraph.
Module L:=SourceSchedulerReleaseLedger.
Module T:=SourceSchedulerReleaseTraversal.
Module R:=SourceArrayReadRange.
Module D:=SourceInstallDependencyCounts.
Theorem rows hash base gate ds jobs:Forall(@NoDup nat)(G.run hash base gate ds jobs).
Proof.
 rewrite Forall_forall;intros row Member;apply In_nth_error in Member;destruct Member as[index At].
 assert(Inside:index<length ds).
 {rewrite<-(G.size hash base gate ds jobs);apply nth_error_Some;rewrite At;discriminate. }
 destruct(G.source hash base gate ds jobs index Inside)as[actual[Read[Unique Rest]]].
 rewrite At in Read;injection Read as Equal;subst actual;exact Unique.
Qed.
Theorem initialized hash base gate ds jobs:L.Valid[](L.initial(G.run hash base gate ds jobs)).
Proof. apply L.initialized,rows. Qed.
Theorem distinct hash base gate ds jobs refs out final ledger:
 L.Runs(L.initial(G.run hash base gate ds jobs))refs[]out final ledger->NoDup ledger.
Proof. intro Run;eapply L.distinct;[apply rows|exact Run]. Qed.
Theorem consumed hash base gate ds jobs refs out final ledger:
 L.Runs(L.initial(G.run hash base gate ds jobs))refs[]out final ledger->
 forall parent key,In(parent,key)ledger->key<length ds /\ In parent(D.dependencies hash base gate ds key).
Proof.
 intros Run parent key Member.
 pose proof(L.preserved _ _ _ _ _ _ Run(initialized hash base gate ds jobs))as[Unique[Rows Cover]].
 destruct(Cover parent key Member)as[frame[At Prefix]].
 pose proof(L.retained_sources _ _ _ _ _ _ Run)as Sources;rewrite L.initial_sources in Sources.
 assert(Lookup:nth_error(G.run hash base gate ds jobs)parent=Some(T.dependencies frame)).
 {rewrite<-Sources;unfold L.sources;rewrite nth_error_map,At;reflexivity. }
 assert(Inside:parent<length ds).
 {rewrite<-(G.size hash base gate ds jobs);apply nth_error_Some;rewrite Lookup;discriminate. }
 destruct(G.source hash base gate ds jobs parent Inside)as[row[Read[RowUnique[Sorted[Later Members]]]]].
 rewrite Lookup in Read;injection Read as Equal;subst row;apply(proj1(Members key)).
 eapply R.prefix_included;exact Prefix.
Qed.
End SourceSchedulerReleaseGraph.
Print Assumptions SourceSchedulerReleaseGraph.distinct.
