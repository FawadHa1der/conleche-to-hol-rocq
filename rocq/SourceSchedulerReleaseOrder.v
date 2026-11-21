(** Actual decrement replies select an ordered subsequence of dependents.
    On the assembled source graph, a release continuation is strictly
    later than its installer and the deferred rest is strictly later
    than the selected minimum. No positivity guard is added to decCount. *)
From Stdlib Require Import Lists.List Sorting.Sorted Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerCountArray SourceSchedulerReleaseCounts
 SourceDependencyGraph SourceDependencyEdgeAssembly.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerReleaseOrder.
Module C:=SourceSchedulerCountArray.
Module R:=SourceSchedulerReleaseCounts.
Module G:=SourceDependencyGraph.
Module E:=SourceDependencyEdgeAssembly.
Theorem included deps:forall counts,incl(snd(R.drop deps counts))deps.
Proof.
 induction deps as[|d rest IH];intros counts value Member;[exact Member|].
 cbn[R.drop]in Member;destruct(C.drop counts d)as[next ready];destruct(R.drop rest next)as[final newly]eqn:Tail.
 pose proof(IH next)as Subset;rewrite Tail in Subset;cbn[snd]in Subset,Member.
 destruct ready;[destruct Member as[Equal|Member];[left;exact Equal|right;apply Subset;exact Member]|right;apply Subset;exact Member].
Qed.
Theorem properties(P:nat->Prop)deps:Forall P deps->forall counts,Forall P(snd(R.drop deps counts)).
Proof.
 intro All;induction All as[|d rest Value All IH];intro counts;[constructor|].
 cbn[R.drop];destruct(C.drop counts d)as[next ready];destruct(R.drop rest next)as[final newly]eqn:Tail.
 pose proof(IH next)as Valid;rewrite Tail in Valid;cbn[snd]in Valid|-*;destruct ready;[constructor;assumption|exact Valid].
Qed.
Theorem distinct deps:NoDup deps->forall counts,NoDup(snd(R.drop deps counts)).
Proof.
 intro All;induction All as[|d rest Absent All IH];intro counts;[constructor|].
 cbn[R.drop];destruct(C.drop counts d)as[next ready];destruct(R.drop rest next)as[final newly]eqn:Tail.
 pose proof(IH next)as Unique;rewrite Tail in Unique;cbn[snd]in Unique|-*;destruct ready;[constructor;[|exact Unique]|exact Unique].
 intro Member;apply Absent;pose proof(included rest next)as Subset;rewrite Tail in Subset;exact(Subset d Member).
Qed.
Theorem ascending deps:StronglySorted Nat.lt deps->forall counts,StronglySorted Nat.lt(snd(R.drop deps counts)).
Proof.
 intro All;induction All as[|d rest All IH Lower];intro counts;[constructor|].
 cbn[R.drop];destruct(C.drop counts d)as[next ready];destruct(R.drop rest next)as[final newly]eqn:Tail.
 pose proof(IH next)as Ordered;rewrite Tail in Ordered;cbn[snd]in Ordered|-*;destruct ready;[constructor;[exact Ordered|]|exact Ordered].
 pose proof(properties(Nat.lt d)rest Lower next)as Later;rewrite Tail in Later;exact Later.
Qed.
Theorem source hash base gate ds n key counts:
 let newly:=snd(R.drop(E.dependents hash base gate ds n key)counts)in
 NoDup newly /\ StronglySorted Nat.lt newly /\ Forall(fun k=>key<k /\ k<n)newly.
Proof.
 split;[apply distinct;apply E.no_duplicate|split;[apply ascending;apply E.ascending|apply properties;apply G.later]].
Qed.
Theorem continuation hash base gate ds n key counts first rest:
 R.splitReady(snd(R.drop(E.dependents hash base gate ds n key)counts))=(Some first,rest)->
 key<first /\ first<n /\ Forall(fun k=>first<k)rest /\ NoDup rest.
Proof.
 intro Run;pose proof(source hash base gate ds n key counts)as[Unique[Ordered Later]].
 destruct(snd(R.drop(E.dependents hash base gate ds n key)counts))as[|head tail];[discriminate|].
 cbn[R.splitReady]in Run;injection Run as Equal Same;subst head tail.
 inversion Later as[|x xs Bound Others];subst x xs;destruct Bound as[Before Inside].
 inversion Ordered as[|x xs Sorted Lowest];subst x xs;inversion Unique as[|x xs Absent Rest];subst x xs.
 repeat split;assumption.
Qed.
End SourceSchedulerReleaseOrder.
Print Assumptions SourceSchedulerReleaseOrder.continuation.
