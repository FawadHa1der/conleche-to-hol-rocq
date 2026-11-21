(** Two deliveries from the same actual scheduler counter history cannot
    both report ready at different receipt positions. Distinct receipt
    indices and their returned values are derived by the mailbox proof. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourcePublicationScheduler SourcePublicationSchedulerReady
 SourceSchedulerReplyMailbox SourceSchedulerReplySteps SourceSchedulerReplyHistory
 SourceSchedulerCountReplies SourceSchedulerCountHistory SourceDependencyGraph SourceInstallDependencyCounts.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerReadyDelivery.
Lemma unique_position(X:Type)(xs:list X):NoDup xs->forall first second value,
 nth_error xs first=Some value->nth_error xs second=Some value->first=second.
Proof.
 intro Unique;induction Unique as[|head rest Fresh Unique IH];intros[|first][|second]value First Second;try discriminate;try reflexivity.
 - cbn[nth_error]in First,Second;injection First as Equal;subst value;exfalso;apply Fresh;eapply nth_error_In;exact Second.
 - cbn[nth_error]in First,Second;injection Second as Equal;subst value;exfalso;apply Fresh;eapply nth_error_In;exact First.
 - f_equal;eapply IH;eassumption.
Qed.
Lemma answers_length events:length(SourceSchedulerCountReplies.answers events)=SourceSchedulerCountHistory.decrements events.
Proof.
 induction events as[|event rest IH];[reflexivity|].
 destruct event;cbn[SourceSchedulerCountReplies.answers SourceSchedulerCountHistory.decrements SourceSchedulerCountHistory.decrement length];rewrite IH;lia.
Qed.
Lemma supported values receipts position key ready:SourceSchedulerReplyHistory.Supported values receipts->
 nth_error receipts position=Some(key,ready)->nth_error values key=Some ready.
Proof.
 intros All At;unfold SourceSchedulerReplyHistory.Supported in All;rewrite Forall_forall in All.
 exact(All(key,ready)(nth_error_In receipts position At)).
Qed.
Theorem once(V:Type)hash base gate ds jobs target events installed receipts returned first second i j:
 SourcePublicationScheduler.Runs V(SourceDependencyGraph.run hash base gate ds jobs)(length ds)target
  (SourcePublicationScheduler.initial V(SourceDependencyGraph.run hash base gate ds jobs)
   (SourceInstallDependencyCounts.value hash base gate ds target))events installed->
 SourceSchedulerReplySteps.Runs(SourceSchedulerReplyMailbox.initial(SourceInstallDependencyCounts.value hash base gate ds target))events receipts returned->
 nth_error receipts first=Some(i,true)->nth_error receipts second=Some(j,true)->first=second.
Proof.
 intros Execution Delivery First Second.
 destruct(SourceSchedulerReplyHistory.initialized _ _ _ _ Delivery)as[Valid[Trace[Answers[Unique Support]]]].
 pose proof(supported _ _ _ _ _ Support First)as FirstRead;pose proof(supported _ _ _ _ _ Support Second)as SecondRead.
 assert(FirstBound:i<SourceSchedulerCountHistory.decrements events).
 {rewrite<-answers_length;apply nth_error_Some;rewrite FirstRead;discriminate. }
 assert(SecondBound:j<SourceSchedulerCountHistory.decrements events).
 {rewrite<-answers_length;apply nth_error_Some;rewrite SecondRead;discriminate. }
 pose proof(SourcePublicationSchedulerReady.once V hash base gate ds jobs target events installed i j
  Execution FirstBound SecondBound FirstRead SecondRead)as Equal;subst j.
 eapply unique_position with(xs:=map fst receipts)(value:=i);[exact Unique| |].
 - rewrite nth_error_map,First;reflexivity.
 - rewrite nth_error_map,Second;reflexivity.
Qed.
End SourceSchedulerReadyDelivery.
Print Assumptions SourceSchedulerReadyDelivery.once.
