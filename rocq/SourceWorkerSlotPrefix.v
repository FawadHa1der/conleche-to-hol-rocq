(** An actual worker reads only strictly earlier slots. Therefore the
    complete worker result is unchanged by any future slot publication. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax SourceDeferredBase SourceDeferredSupport SourceViewMap SourceWorkerView
 SourceWorkerResult SourcePredictionLookup SourcePredictionPast SourcePredictionCounters SourceSkelCounters
 SourcePublishedCommit.
Import ListNotations.
Unset Implicit Arguments.
Module SourceWorkerSlotPrefix.
Import SourceDeferredBase.
Definition EqualBefore k(S T:Slots):=forall j,j<k->nth_error S j=nth_error T j.
Lemma gathered A(f g:Name->option A)names:(forall n,f n=g n)->
 SourceViewMap.gather f names=SourceViewMap.gather g names.
Proof.
 intro Equal;induction names;[reflexivity|].
 cbn[SourceViewMap.gather];rewrite Equal,IHnames;reflexivity.
Qed.
Theorem view ds hash parts k slots other:0<parts->EqualBefore k slots other->
 SourceWorkerView.make hash(SourcePredictionLookup.actual ds hash parts)slots
 (SourceSkelCounters.predictedEnd(firstn k ds)0)=
 SourceWorkerView.make hash(SourcePredictionLookup.actual ds hash parts)other
 (SourceSkelCounters.predictedEnd(firstn k ds)0).
Proof.
 intros Parts Equal;set(B:=SourcePredictionLookup.actual ds hash parts).
 set(v:=SourceSkelCounters.predictedEnd(firstn k ds)0).
 assert(Indexed:forall n,SourceDeferredSupport.indexed hash B slots v n=
  SourceDeferredSupport.indexed hash B other v n).
 {intro n;unfold SourceDeferredSupport.indexed;destruct(baseGet hash B n)as[[c[r j]]|]eqn:Hit;[|reflexivity].
  destruct(c<?v)eqn:Inside;[|reflexivity];apply Nat.ltb_lt in Inside.
  pose proof(SourcePredictionPast.at_record ds hash parts k n c r j Parts Hit Inside)as Past.
  unfold slotGet;rewrite(Equal r Past);reflexivity. }
 assert(Tables:forall n,findTable hash B slots v n=findTable hash B other v n).
 {intro n;unfold findTable;destruct(baseGet hash B n)as[[c[r j]]|]eqn:Hit;[|reflexivity].
  destruct(c<?v)eqn:Inside;[|reflexivity];apply Nat.ltb_lt in Inside.
  pose proof(SourcePredictionPast.at_record ds hash parts k n c r j Parts Hit Inside)as Past.
  unfold slotTables;rewrite(Equal r Past);reflexivity. }
 unfold SourceWorkerView.make;rewrite(gathered _ _ _ _ Indexed),(gathered _ _ _ _ Tables);reflexivity.
Qed.
Theorem worker mode fuel pins missing ds hash parts k slots other:0<parts->k<length ds->
 EqualBefore k slots other->
 SourceWorkerResult.workerRes mode fuel pins missing ds hash(SourcePredictionLookup.actual ds hash parts)slots
 (SourcePublishedCommit.counters ds hash parts)k=
 SourceWorkerResult.workerRes mode fuel pins missing ds hash(SourcePredictionLookup.actual ds hash parts)other
 (SourcePublishedCommit.counters ds hash parts)k.
Proof.
 intros Parts Inside Equal;unfold SourceWorkerResult.workerRes,SourcePublishedCommit.counters.
 rewrite(SourcePredictionCounters.counter_at ds hash parts k Parts Inside).
 destruct(nth_error ds k);[rewrite(view ds hash parts k slots other Parts Equal)|];reflexivity.
Qed.
End SourceWorkerSlotPrefix.
Print Assumptions SourceWorkerSlotPrefix.worker.
