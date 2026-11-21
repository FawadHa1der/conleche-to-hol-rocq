(** Once-ready for actual overlapping calls, with the decrement bound
    derived from source tokens. The remaining worker projection must
    identify issued labels with its cursor and dependency-walk ledger. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceSchedulerLabelledRef SourceSchedulerLabelAccounting
 SourceSchedulerCountHistory SourceSchedulerCountReplies SourceSchedulerDependencyTokens
 SourceSchedulerTargetTokens SourceSchedulerReleaseLedger SourceDependencyGraph SourceInstallDependencyCounts.
Unset Implicit Arguments.
Module SourceSchedulerOverlappingTokens.
Module L:=SourceSchedulerLabelledRef.
Module A:=SourceSchedulerLabelAccounting.
Module C:=SourceSchedulerCountHistory.
Module R:=SourceSchedulerCountReplies.
Module T:=SourceSchedulerDependencyTokens.
Module E:=SourceSchedulerTargetTokens.
Module W:=SourceSchedulerReleaseLedger.
Module G:=SourceDependencyGraph.
Module D:=SourceInstallDependencyCounts.
Theorem bounded tokens events out:L.Runs(L.initial(length tokens))events out->
 NoDup(L.issued out)->incl(L.issued out)tokens->C.decrements events<=length tokens.
Proof.
 intros Run Unique Included;pose proof(A.bound _ _ _ Run Unique)as Count.
 pose proof(NoDup_incl_length Unique Included);lia.
Qed.
Theorem once tokens events out first second:L.Runs(L.initial(length tokens))events out->
 NoDup(L.issued out)->incl(L.issued out)tokens->
 first<C.decrements events->second<C.decrements events->
 nth_error(R.answers events)first=Some true->nth_error(R.answers events)second=Some true->first=second.
Proof.
 intros Run Unique Included First Second FirstRead SecondRead.
 exact(R.ready_once(length tokens)events(L.reference out)first second
  (L.projection _ _ _ Run)(bounded tokens events out Run Unique Included)First Second FirstRead SecondRead).
Qed.
Theorem source hash base gate ds jobs refs frames final ledger target passed events out first second:
 W.Runs(W.initial(G.run hash base gate ds jobs))refs nil frames final ledger->
 L.Runs(L.initial(D.value hash base gate ds target))events out->
 L.issued out=E.withCursor passed target ledger->
 first<C.decrements events->second<C.decrements events->
 nth_error(R.answers events)first=Some true->nth_error(R.answers events)second=Some true->first=second.
Proof.
 intros Walk Run Issued First Second FirstRead SecondRead.
 destruct(E.source_with_cursor hash base gate ds jobs refs frames final ledger target passed Walk)as[Unique Included].
 rewrite<-Issued in Unique,Included;rewrite<-(T.initial_size hash base gate ds target)in Run.
 exact(once(T.initial hash base gate ds target)events out first second Run Unique Included First Second FirstRead SecondRead).
Qed.
End SourceSchedulerOverlappingTokens.
Print Assumptions SourceSchedulerOverlappingTokens.source.
