(** Compute all phase-B observations and rows using a terminating source
    value-level schedule with the actual max-one/min-jobs worker count. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax CachedPending CachedPoolResults CachedPoolExecution CachedPoolSchedule
 CachedPoolScheduleReplay CachedPoolScheduleDrive CachedPoolScheduleCollected.
Import ListNotations.
Unset Implicit Arguments.
Module CachedScheduledChecks.
Definition count jobs n:=Nat.max 1(Nat.min jobs n).
Definition state mode fe pcs jobs:=CachedPoolScheduleDrive.execute mode fe pcs(count jobs(length pcs)).
Definition check mode fe pcs jobs:=CachedPending.collect pcs
 (CachedPoolResults.merge(CachedPending.Result nat)(repeat None(length pcs))(CachedPoolSchedule.groups(state mode fe pcs jobs)))0.
Lemma positive jobs n:0<count jobs n.
Proof. unfold count;pose proof(Nat.le_max_l 1(Nat.min jobs n));lia. Qed.
Theorem executed mode fe pcs jobs:CachedPoolExecution.run mode fe pcs(CachedPoolSchedule.streams(state mode fe pcs jobs))=
 Some(check mode fe pcs jobs).
Proof.
 destruct(CachedPoolScheduleDrive.complete mode fe pcs(count jobs(length pcs)))as[Trace Finished].
 unfold CachedPoolExecution.run;rewrite(CachedPoolScheduleReplay.finished_gather mode fe pcs(count jobs(length pcs))
  (state mode fe pcs jobs)Trace Finished);reflexivity.
Qed.
Theorem exact mode fe pcs jobs:check mode fe pcs jobs=CachedPending.walk mode fe pcs.
Proof.
 destruct(CachedPoolScheduleDrive.complete mode fe pcs(count jobs(length pcs)))as[Trace Finished].
 pose proof(CachedPoolScheduleCollected.collected mode fe pcs(count jobs(length pcs))(positive jobs(length pcs))
  (state mode fe pcs jobs)Trace Finished)as Result.
 rewrite executed in Result;injection Result;trivial.
Qed.
End CachedScheduledChecks.
Print Assumptions CachedScheduledChecks.executed.
Print Assumptions CachedScheduledChecks.exact.
