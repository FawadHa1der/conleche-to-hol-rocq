(** Per-index accounting across workers' real returned accumulators and
    in-progress chunks. Moving a held computation into its accumulator
    preserves occupancy; claiming a chunk increases only that index. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceDependencyFineTasks ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDependencyFineOccupancy.
Module T:=SourceDependencyFineTasks.
Section Tasks.
Context(Payload Value:Type).
Local Abbreviation W:=(T.Worker Payload Value).
Definition weight:=T.occupancy Payload Value.
Definition total:=T.total Payload Value.
Lemma replace key ws:forall i old new,nth_error ws i=Some old->
 total key(ExportRoundsSet.set W ws i new)+weight key old=total key ws+weight key new.
Proof.
 induction ws as[|head rest IH];intros[|i]old new At;try discriminate.
 - cbn[nth_error]in At;injection At as Same;subst old;cbn[ExportRoundsSet.set total T.total fold_right];unfold weight;lia.
 - cbn[nth_error]in At;cbn[ExportRoundsSet.set total T.total fold_right].
   pose proof(IH i old new At);unfold total,T.total,weight in *;lia.
Qed.
Lemma replace_add key ws i old new amount:nth_error ws i=Some old->weight key new=weight key old+amount->
 total key(ExportRoundsSet.set W ws i new)=total key ws+amount.
Proof. intros At Weight;pose proof(replace key ws i old new At);lia. Qed.
Lemma receipt_count key(acc:list(nat*Value))index(value:Value):
 count_occ Nat.eq_dec(map fst(acc++[(index,value)]))key=
 count_occ Nat.eq_dec(map fst acc)key+(if key=?index then 1 else 0).
Proof.
 rewrite map_app,count_occ_app;cbn[map count_occ fst];destruct(Nat.eq_dec index key)as[Equal|Different].
 - subst index;rewrite Nat.eqb_refl;reflexivity.
 - assert(NotEqual:(key=?index)=false)by(apply Nat.eqb_neq;congruence);rewrite NotEqual;reflexivity.
Qed.
Theorem claim key worker index item:T.phase Payload Value worker=T.Ready->
 weight key(T.mkWorker Payload Value(T.Held index item)(T.receipts Payload Value worker))=
 weight key worker+(if key=?index then 1 else 0).
Proof.
 intro Phase;unfold weight,T.occupancy;cbn[T.phase T.receipts];rewrite Phase;lia.
Qed.
Theorem absent key worker:T.phase Payload Value worker=T.Ready->
 weight key(T.mkWorker Payload Value T.Done(T.receipts Payload Value worker))=weight key worker.
Proof. intro Phase;unfold weight,T.occupancy;cbn[T.phase T.receipts];rewrite Phase;reflexivity. Qed.
Theorem compute key worker index item value:T.phase Payload Value worker=T.Held index item->
 weight key(T.mkWorker Payload Value T.Ready(T.receipts Payload Value worker++[(index,value)]))=weight key worker.
Proof.
 intro Phase;unfold weight,T.occupancy;cbn[T.phase T.receipts];rewrite Phase,receipt_count;lia.
Qed.
Theorem finished key ws:Forall(fun worker=>T.phase Payload Value worker=T.Done)ws->
 total key ws=count_occ Nat.eq_dec(map fst(concat(map(T.receipts Payload Value)ws)))key.
Proof.
 intro All;induction All as[|worker rest Phase Tail IH];[reflexivity|].
 cbn[total T.total fold_right map concat];rewrite map_app,count_occ_app,<-IH.
 change(weight key worker+total key rest=count_occ Nat.eq_dec(map fst(T.receipts Payload Value worker))key+total key rest).
 f_equal;unfold weight,T.occupancy;rewrite Phase;lia.
Qed.
End Tasks.
End SourceDependencyFineOccupancy.
Print Assumptions SourceDependencyFineOccupancy.finished.
