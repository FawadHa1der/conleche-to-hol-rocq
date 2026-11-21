(** The source dependency graph and initial count array yield globally
    distinct delivered ready records for every shared scheduler run.
    No per-counter history matching or ready-uniqueness premise remains. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceSchedulerGlobalState SourceSchedulerGlobalSteps SourceSchedulerGlobalPreservation
 SourceSchedulerGlobalProjection SourceSchedulerReadyRecords SourceSchedulerCounterCells SourceSchedulerDeliveredExecution
 SourceInstallPublicationLedger SourceDependencyGraph SourceInstallDependencyCounts.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerGlobalReady.
Section Payload.
Context(V:Type).
Definition values hash base gate ds:=SourceInstallDependencyCounts.values hash base gate ds 0(length ds).
Definition initial hash base gate ds jobs:=SourceSchedulerGlobalState.initial V(SourceDependencyGraph.run hash base gate ds jobs)(values hash base gate ds).
Theorem values_length hash base gate ds:length(values hash base gate ds)=length ds.
Proof. unfold values,SourceInstallDependencyCounts.values;rewrite length_map,length_seq;lia. Qed.
Lemma seq_read amount:forall start index,index<amount->nth_error(seq start amount)index=Some(start+index).
Proof.
 induction amount as[|amount IH];intros start[|index]Bound;try lia.
 - cbn[seq nth_error];f_equal;lia.
 - cbn[seq nth_error];rewrite IH by lia;f_equal;lia.
Qed.
Theorem values_at hash base gate ds target:target<length ds->
 nth_error(values hash base gate ds)target=Some(SourceInstallDependencyCounts.value hash base gate ds target).
Proof.
 intro Inside;unfold values,SourceInstallDependencyCounts.values;rewrite Nat.sub_0_r,nth_error_map,seq_read by exact Inside;reflexivity.
Qed.
Theorem initialized hash base gate ds jobs:SourceSchedulerGlobalState.Valid V(SourceDependencyGraph.run hash base gate ds jobs)(length ds)(initial hash base gate ds jobs).
Proof. unfold initial;rewrite<-(values_length hash base gate ds);apply SourceSchedulerGlobalState.initialized. Qed.
Theorem receipt_bound rows n s event receipt out:SourceSchedulerGlobalState.Valid V rows n s->SourceSchedulerGlobalSteps.Step V rows n s event receipt out->
 forall key index ready,receipt=Some(key,(index,ready))->key<n.
Proof.
 intros[_[_[_ Size]]]Run;destruct Run;intros key0 index0 ready0 Equal;try discriminate.
 injection Equal as Key Index Ready;subst key0 index0 ready0.
 rewrite<-Size;apply nth_error_Some;rewrite H;discriminate.
Qed.
Theorem receipts_bounded rows n s events receipts out:SourceSchedulerGlobalSteps.Runs V rows n s events receipts out->SourceSchedulerGlobalState.Valid V rows n s->
 Forall(fun receipt=>fst receipt<n)receipts.
Proof.
 intro Run;induction Run as[s|s event receipt mid events receipts out First Rest IH];intro Before;[constructor|].
 pose proof(IH(SourceSchedulerGlobalPreservation.one V rows n s event receipt mid Before First))as Tail.
 destruct receipt as[[key[index ready]]|];cbn[SourceSchedulerGlobalSteps.emit];[constructor;[eapply receipt_bound;[exact Before|exact First|reflexivity]|exact Tail]|exact Tail].
Qed.
Theorem target_once hash base gate ds jobs target events receipts out:target<length ds->
 SourceSchedulerGlobalSteps.Runs V(SourceDependencyGraph.run hash base gate ds jobs)(length ds)(initial hash base gate ds jobs)events receipts out->
 forall first second i j,nth_error(SourceSchedulerGlobalProjection.selected _ target receipts)first=Some(i,true)->
 nth_error(SourceSchedulerGlobalProjection.selected _ target receipts)second=Some(j,true)->first=second.
Proof.
 intros Inside Run first second i j First Second.
 destruct(SourceSchedulerGlobalState.initial_projection V(SourceDependencyGraph.run hash base gate ds jobs)(values hash base gate ds)target
  (SourceInstallDependencyCounts.value hash base gate ds target)(values_at hash base gate ds target Inside))as[cell[At Init]].
 destruct(SourceSchedulerGlobalProjection.history V _ _ target _ _ _ _ Run(initialized hash base gate ds jobs)cell At)as[after[After Trace]].
 unfold initial in Trace;rewrite Init in Trace.
 eapply SourceSchedulerDeliveredExecution.ready_once;[exact Trace|exact First|exact Second].
Qed.
Theorem unique hash base gate ds jobs events receipts out:
 SourceSchedulerGlobalSteps.Runs V(SourceDependencyGraph.run hash base gate ds jobs)(length ds)(initial hash base gate ds jobs)events receipts out->
 NoDup(SourceSchedulerReadyRecords.ready receipts).
Proof.
 intro Run;apply SourceInstallPublicationLedger.distinct;intros target Member.
 pose proof(SourceSchedulerReadyRecords.bounded(length ds)receipts
  (receipts_bounded _ _ _ _ _ _ Run(initialized hash base gate ds jobs)))as Bounds.
 rewrite Forall_forall in Bounds;pose proof(Bounds target Member)as Inside.
 rewrite SourceSchedulerReadyRecords.selected_count;apply SourceSchedulerReadyRecords.once.
 intros first second i j First Second;eapply target_once;[exact Inside|exact Run|exact First|exact Second].
Qed.
End Payload.
End SourceSchedulerGlobalReady.
Print Assumptions SourceSchedulerGlobalReady.target_once.
Print Assumptions SourceSchedulerGlobalReady.unique.
