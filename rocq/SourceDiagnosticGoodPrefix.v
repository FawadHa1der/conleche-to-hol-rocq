(** The actual worker's goodB is fixed once its own slot and all earlier
    slots have been published, including failures and duplicate names. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceDiagnosticWorkerResult SourceDiagnosticResult SourceWorkerPrediction
 SourceCommitSlotPrefix SourceWorkerSlotPrefix SourcePredictionCounters SourcePublishedCommit SourceSkelCounters
 SourcePredictionLookup SourceInstallSkel.
Unset Implicit Arguments.
Module SourceDiagnosticGoodPrefix.
Module W:=SourceDiagnosticWorkerResult.
Module R:=SourceDiagnosticResult.
Theorem computed mode fuel pins ds hash parts k used left right:0<parts->k<length ds->
 SourceWorkerSlotPrefix.EqualBefore(S k)left right->
 W.goodB ds hash(SourcePredictionLookup.actual ds hash parts)left(SourcePublishedCommit.counters ds hash parts)k
  (W.workerRes mode fuel pins ds hash(SourcePredictionLookup.actual ds hash parts)used(SourcePublishedCommit.counters ds hash parts)k)=
 W.goodB ds hash(SourcePredictionLookup.actual ds hash parts)right(SourcePublishedCommit.counters ds hash parts)k
  (W.workerRes mode fuel pins ds hash(SourcePredictionLookup.actual ds hash parts)used(SourcePublishedCommit.counters ds hash parts)k).
Proof.
 intros Parts Inside Equal.
 assert(Counter:nth_error(SourcePublishedCommit.counters ds hash parts)k=
  Some(SourceSkelCounters.predictedEnd(firstn k ds)0))by(apply SourcePredictionCounters.counter_at;assumption).
 destruct(nth_error ds k)as[d|]eqn:Decl.
 - destruct(W.workerRes mode fuel pins ds hash(SourcePredictionLookup.actual ds hash parts)used
    (SourcePublishedCommit.counters ds hash parts)k)as[error|[[L Q]vg]]eqn:Worker.
   + unfold W.goodB;rewrite Decl,Counter;reflexivity.
   + assert(Erased:SourceWorkerResult.SourceWorkerResult.workerRes mode fuel pins(R.tag W.missing)ds hash
      (SourcePredictionLookup.actual ds hash parts)used(SourcePublishedCommit.counters ds hash parts)k=inr(L,Q,vg)).
     {rewrite<-W.erase,Worker;reflexivity. }
     destruct(SourceWorkerPrediction.worker mode fuel pins(R.tag W.missing)ds hash
      (SourcePredictionLookup.actual ds hash parts)used(SourcePublishedCommit.counters ds hash parts)k d
      (SourceSkelCounters.predictedEnd(firstn k ds)0)L Q vg Decl Counter Erased)as[Names Count].
     unfold W.goodB;rewrite Decl,Counter.
     rewrite(SourceCommitSlotPrefix.commit ds hash parts(S k)left right
       (SourceSkelCounters.predictedEnd(firstn k ds)0)L Q Parts Equal).
     * reflexivity.
     * rewrite(SourceCommitSlotPrefix.end_next ds k d Decl),Count;lia.
 - unfold W.goodB;rewrite Decl;reflexivity.
Qed.
End SourceDiagnosticGoodPrefix.
Print Assumptions SourceDiagnosticGoodPrefix.computed.
