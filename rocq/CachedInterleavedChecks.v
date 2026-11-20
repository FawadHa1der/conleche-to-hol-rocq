(** Compute fresh checks with separate pure-result, shared minimum-update,
    and local append steps, using the actual source worker count. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import CachedPoolInterleaving CachedPoolInterleavingDrive
 CachedPoolInterleavingCollected CachedScheduledChecks CachedPending.
Unset Implicit Arguments.
Module CachedInterleavedChecks.
Definition state mode fe pcs jobs:=CachedPoolInterleavingDrive.execute mode fe pcs
 (CachedScheduledChecks.count jobs(length pcs)).
Definition check mode fe pcs jobs:=CachedPoolInterleavingCollected.collect pcs(state mode fe pcs jobs).
Theorem exact mode fe pcs jobs:check mode fe pcs jobs=CachedPending.walk mode fe pcs.
Proof.
 destruct(CachedPoolInterleavingDrive.complete mode fe pcs(CachedScheduledChecks.count jobs(length pcs)))as[Trace Finished].
 exact(CachedPoolInterleavingCollected.exact mode fe pcs(CachedScheduledChecks.count jobs(length pcs))
  (state mode fe pcs jobs)(CachedScheduledChecks.positive jobs(length pcs))Trace Finished).
Qed.
Theorem scheduled mode fe pcs jobs:check mode fe pcs jobs=CachedScheduledChecks.check mode fe pcs jobs.
Proof. rewrite exact,CachedScheduledChecks.exact;reflexivity. Qed.
End CachedInterleavedChecks.
Print Assumptions CachedInterleavedChecks.exact.
