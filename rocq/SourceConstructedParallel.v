(** Fully computed logical parallel installation: actual prediction,
    finite worker-slot construction, and ordered delivery. No supplied
    base, slot contents, worker results, counters or reply list. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax CachedInstallDriver SourceRecordInstall SourceWorkerResult SourceParallelCommit
 SourcePredictionLookup SourcePublishedCommit SourcePublishedParallel SourceConstructedSlots.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedParallel.
Definition replies(ds:list Declaration):=map(@Some nat)(seq 0(length ds)).
Lemma replies_at ds k:k<length ds->nth_error(replies ds)k=Some(Some k).
Proof.
 intro Inside;unfold replies;rewrite nth_error_map,(SourcePredictionLookup.sequence_at(length ds)0 k Inside);reflexivity.
Qed.
Definition run mode fuel pins missing ds hash parts:=
 SourceParallelCommit.run mode fuel pins missing ds hash(SourcePredictionLookup.actual ds hash parts)
 (SourceConstructedSlots.all mode fuel pins missing ds hash parts)
 (SourcePublishedCommit.counters ds hash parts)(replies ds).
Theorem exact mode fuel pins missing ds hash parts:0<parts->
 run mode fuel pins missing ds hash parts=
 SourceParallelCommit.Verdict(CachedInstallDriver.install(SourceRecordInstall.immediate mode fuel pins)ds CachedInstallDriver.initial).
Proof.
 intro Parts;unfold run;apply SourcePublishedParallel.run;[exact Parts|apply replies_at|].
 exact(SourceConstructedSlots.complete mode fuel pins missing ds hash parts Parts).
Qed.
End SourceConstructedParallel.
Print Assumptions SourceConstructedParallel.exact.
