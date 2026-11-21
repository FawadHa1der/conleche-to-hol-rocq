(** Invariants for the actual claim/compute task coordinator. Coverage is
    expressed through workers' accumulators and held chunks; there is no
    ghost guard in the executable transition. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceDependencyFineTasks SourceDependencyFineOccupancy
 SourceSchedulerCountCalls SourceDependencyGroupBounds ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDependencyFineInvariant.
Module T:=SourceDependencyFineTasks.
Module O:=SourceDependencyFineOccupancy.
Module R:=SourceSchedulerCountCalls.
Section Tasks.
Context(Payload Value:Type)(fine:list Payload)(compute:Payload->Value).
Local Abbreviation W:=(T.Worker Payload Value).
Local Abbreviation S:=(T.State Payload Value).
Definition Receipt(receipt:nat*Value):=exists item,nth_error fine(fst receipt)=Some item /\ snd receipt=compute item.
Definition Worker(worker:W):=Forall Receipt(T.receipts Payload Value worker) /\
 match T.phase Payload Value worker with T.Held index item=>nth_error fine index=Some item|_=>True end.
Definition Coverage cursor ws:=forall key,key<length fine->
 T.total Payload Value key ws=if key<?cursor then 1 else 0.
Definition Halted cursor(worker:W):=T.phase Payload Value worker=T.Done->length fine<=cursor.
Definition Good cursor(s:S):=R.Ready cursor(T.counter Payload Value s) /\
 Forall Worker(T.workers Payload Value s) /\ Coverage cursor(T.workers Payload Value s) /\
 Forall(Halted cursor)(T.workers Payload Value s).
Lemma lookup A(P:A->Prop)xs:Forall P xs->forall i x,nth_error xs i=Some x->P x.
Proof. intros All i x At;rewrite Forall_forall in All;apply All;eapply nth_error_In;exact At. Qed.
Lemma ready_worker acc:Forall Receipt acc->Worker(T.mkWorker Payload Value T.Ready acc).
Proof. intro All;split;[exact All|exact I]. Qed.
Lemma held_worker acc index item:Forall Receipt acc->nth_error fine index=Some item->
 Worker(T.mkWorker Payload Value(T.Held index item)acc).
Proof. intros All At;split;assumption. Qed.
Lemma done_worker acc:Forall Receipt acc->Worker(T.mkWorker Payload Value T.Done acc).
Proof. intro All;split;[exact All|exact I]. Qed.
Lemma computed_worker worker index item:T.phase Payload Value worker=T.Held index item->Worker worker->
 Worker(T.mkWorker Payload Value T.Ready(T.receipts Payload Value worker++[(index,compute item)])).
Proof.
 intros Phase[All Held];rewrite Phase in Held;apply ready_worker;apply Forall_app;split;[exact All|].
 constructor;[exists item;split;[exact Held|reflexivity]|constructor].
Qed.
Lemma repeat_forall A(P:A->Prop)value:P value->forall count,Forall P(repeat value count).
Proof. intros Valid count;induction count;constructor;assumption. Qed.
Lemma halted_monotone before after ws:before<=after->Forall(Halted before)ws->Forall(Halted after)ws.
Proof.
 intros Increase All;eapply Forall_impl;[|exact All];intros worker Ready Done;pose proof(Ready Done);lia.
Qed.
Lemma repeat_empty key count:T.total Payload Value key(repeat(T.mkWorker Payload Value T.Ready[])count)=0.
Proof.
 induction count;[reflexivity|cbn[repeat T.total fold_right T.occupancy T.receipts T.phase map count_occ];exact IHcount].
Qed.
Theorem initial jobs:Good 0(T.initial Payload Value jobs).
Proof.
 split;[apply R.initial|].
 split;[apply repeat_forall;apply ready_worker;constructor|].
 split.
 - intros key Inside;cbn[T.initial T.workers];rewrite repeat_empty;assert(Outside:(key<?0)=false)by(apply Nat.ltb_ge;lia);rewrite Outside;reflexivity.
 - apply repeat_forall;intro Impossible;discriminate.
Qed.
End Tasks.
End SourceDependencyFineInvariant.
Print Assumptions SourceDependencyFineInvariant.initial.
