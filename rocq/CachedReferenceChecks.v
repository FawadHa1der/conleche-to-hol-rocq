(** Compute phase B by executing the concrete reference protocol; the
    computed result is the exact serial checker verdict. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import CachedPoolReferences CachedPoolReferenceDrive CachedPoolReferenceMacroRuns
 CachedPoolReferenceCollected CachedScheduledChecks CachedPending.
Unset Implicit Arguments.
Module CachedReferenceChecks.
Definition state mode fe pcs jobs:=CachedPoolReferenceDrive.execute mode fe pcs(CachedScheduledChecks.count jobs(length pcs)).
Definition check mode fe pcs jobs:=CachedPoolReferenceCollected.collect pcs(state mode fe pcs jobs).
Theorem execution mode fe pcs jobs:
 CachedPoolReferences.Runs mode fe pcs(CachedPoolReferences.initial(CachedScheduledChecks.count jobs(length pcs))(length pcs))(state mode fe pcs jobs) /\
 CachedPoolReferences.finished(state mode fe pcs jobs)=true.
Proof. apply CachedPoolReferenceMacroRuns.complete. Qed.
Theorem exact mode fe pcs jobs:check mode fe pcs jobs=CachedPending.walk mode fe pcs.
Proof.
 destruct(execution mode fe pcs jobs)as[Trace Finished].
 exact(CachedPoolReferenceCollected.exact mode fe pcs(CachedScheduledChecks.count jobs(length pcs))
  (state mode fe pcs jobs)(CachedScheduledChecks.positive jobs(length pcs))Trace Finished).
Qed.
Theorem scheduled mode fe pcs jobs:check mode fe pcs jobs=CachedScheduledChecks.check mode fe pcs jobs.
Proof. rewrite exact,CachedScheduledChecks.exact;reflexivity. Qed.
End CachedReferenceChecks.
Print Assumptions CachedReferenceChecks.execution.
Print Assumptions CachedReferenceChecks.exact.
