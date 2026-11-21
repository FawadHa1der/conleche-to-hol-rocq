(** depsChunk computes each initial count from the actual recDeps result,
    adding exactly one cursor token. Empty/out-of-range records have
    count one, not zero. All count references start in the proven state. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceInstallRecordDependencies SourceSchedulerCountArray SourceSchedulerCountCalls.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallDependencyCounts.
Module D:=SourceInstallRecordDependencies.
Module C:=SourceSchedulerCountArray.
Definition dependencies hash base gate(ds:list Declaration)k:=match nth_error ds k with
 |None=>[]|Some declaration=>D.run hash base gate k declaration end.
Definition value hash base gate ds k:=length(dependencies hash base gate ds k)+1.
Definition values hash base gate ds lo hi:=map(value hash base gate ds)(seq lo(hi-lo)).
Definition refs hash base gate ds lo hi:=C.initial(values hash base gate ds lo hi).
Theorem distinct hash base gate ds k:NoDup(dependencies hash base gate ds k).
Proof. unfold dependencies;destruct(nth_error ds k);[apply D.distinct|constructor]. Qed.
Theorem earlier hash base gate ds k:Forall(fun dep=>dep<k)(dependencies hash base gate ds k).
Proof.
 unfold dependencies;destruct(nth_error ds k)as[declaration|];[|constructor].
 pose proof(D.earlier hash base gate k declaration)as All.
 eapply Forall_impl;[|exact All];intros dep[Less Gate];exact Less.
Qed.
Theorem positive hash base gate ds k:0<value hash base gate ds k.
Proof. unfold value;lia. Qed.
Theorem bounded hash base gate ds k:value hash base gate ds k<=S k.
Proof.
 assert(Count:length(dependencies hash base gate ds k)<=length(seq 0 k)).
 {apply NoDup_incl_length;[apply distinct|].
  intros dep Member;apply in_seq;split;[lia|].
  pose proof(earlier hash base gate ds k)as All;rewrite Forall_forall in All;exact(All dep Member). }
 unfold value;rewrite length_seq in Count;lia.
Qed.
Theorem ready hash base gate ds lo hi:C.Ready(values hash base gate ds lo hi)(refs hash base gate ds lo hi).
Proof. apply C.initial_ready. Qed.
Theorem size hash base gate ds lo hi:length(refs hash base gate ds lo hi)=hi-lo.
Proof. unfold refs,C.initial,values;rewrite !length_map,length_seq;reflexivity. Qed.
Theorem all_positive hash base gate ds lo hi:Forall(fun n=>0<n)(values hash base gate ds lo hi).
Proof.
 rewrite Forall_forall;intros n Member;apply in_map_iff in Member;destruct Member as[k[<- Inside]];apply positive.
Qed.
End SourceInstallDependencyCounts.
Print Assumptions SourceInstallDependencyCounts.ready.
Print Assumptions SourceInstallDependencyCounts.bounded.
