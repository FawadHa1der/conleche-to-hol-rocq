(** Every newly delivered true reply is fresh relative to all prior
    delivered ready records. This follows from the actual shared run,
    so routing does not need an executable freshness check. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerGlobalSteps SourceSchedulerGlobalReady SourceSchedulerReadyRecords
 SourceDependencyGraph SourceInstallDependencyCounts.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerReadyPrefix.
Lemma ready_append first second:SourceSchedulerReadyRecords.ready(first++second)=SourceSchedulerReadyRecords.ready first++SourceSchedulerReadyRecords.ready second.
Proof.
 induction first as[|[key[index flag]]rest IH];[reflexivity|].
 destruct flag;cbn[app SourceSchedulerReadyRecords.ready];rewrite IH;reflexivity.
Qed.
Theorem append(V:Type)rows n s events receipts mid tail replies out:SourceSchedulerGlobalSteps.Runs V rows n s events receipts mid->
 SourceSchedulerGlobalSteps.Runs V rows n mid tail replies out->SourceSchedulerGlobalSteps.Runs V rows n s(events++tail)(receipts++replies)out.
Proof.
 intro Run;induction Run as[s|s event receipt mid events receipts last First Rest IH];intro Tail;[exact Tail|].
 replace(SourceSchedulerGlobalSteps.emit _ event events++tail)with(SourceSchedulerGlobalSteps.emit _ event(events++tail))by(destruct event;reflexivity).
 replace(SourceSchedulerGlobalSteps.emit _ receipt receipts++replies)with(SourceSchedulerGlobalSteps.emit _ receipt(receipts++replies))by(destruct receipt;reflexivity).
 eapply SourceSchedulerGlobalSteps.more;[exact First|apply IH;exact Tail].
Qed.
Theorem extend(V:Type)hash base gate ds jobs events receipts s event receipt out:
 SourceSchedulerGlobalSteps.Runs V(SourceDependencyGraph.run hash base gate ds jobs)(length ds)(SourceSchedulerGlobalReady.initial V hash base gate ds jobs)events receipts s->
 SourceSchedulerGlobalSteps.Step V(SourceDependencyGraph.run hash base gate ds jobs)(length ds)s event receipt out->
 SourceSchedulerGlobalSteps.Runs V(SourceDependencyGraph.run hash base gate ds jobs)(length ds)(SourceSchedulerGlobalReady.initial V hash base gate ds jobs)
 (events++SourceSchedulerGlobalSteps.emit _ event[])(receipts++SourceSchedulerGlobalSteps.emit _ receipt[])out.
Proof. intros Run One;eapply append;[exact Run|eapply SourceSchedulerGlobalSteps.more;[exact One|constructor]]. Qed.
Theorem fresh(V:Type)hash base gate ds jobs events receipts s event key index out:
 SourceSchedulerGlobalSteps.Runs V(SourceDependencyGraph.run hash base gate ds jobs)(length ds)(SourceSchedulerGlobalReady.initial V hash base gate ds jobs)events receipts s->
 SourceSchedulerGlobalSteps.Step V(SourceDependencyGraph.run hash base gate ds jobs)(length ds)s event(Some(key,(index,true)))out->
 ~In key(SourceSchedulerReadyRecords.ready receipts).
Proof.
 intros Run One;pose proof(SourceSchedulerGlobalReady.unique V hash base gate ds jobs _ _ _
  (extend V hash base gate ds jobs events receipts s event(Some(key,(index,true)))out Run One))as Unique.
 rewrite ready_append in Unique;cbn[SourceSchedulerGlobalSteps.emit SourceSchedulerReadyRecords.ready]in Unique.
 apply NoDup_rev in Unique;rewrite rev_app_distr in Unique;cbn[rev app]in Unique.
 inversion Unique as[|head rest Absent Tail];subst head rest.
 intro Member;apply Absent;apply in_rev;rewrite rev_involutive;exact Member.
Qed.
End SourceSchedulerReadyPrefix.
Print Assumptions SourceSchedulerReadyPrefix.fresh.
