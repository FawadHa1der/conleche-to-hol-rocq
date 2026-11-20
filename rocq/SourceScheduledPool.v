(** Both phases computed from declarations: predicted worker slots and
    a terminating phase-B value-level schedule, with no observation inputs. *)
From ConLeche Require Import Syntax SourceIndex CachedInstallDriver CachedPending SourceRecordInstall
 SourceParallelCommit SourceParallelPool SourceConstructedParallel SourceConstructedPool CachedScheduledChecks.
Unset Implicit Arguments.
Module SourceScheduledPool.
Definition executed mode fuel pins missing ds hash parts jobs:SourceParallelPool.Failure+Env:=
 match SourceConstructedParallel.run mode fuel pins missing ds hash parts with
 |SourceParallelCommit.Mispredicted k i why=>inl(SourceParallelPool.PredictionFailure k i why)
 |SourceParallelCommit.Verdict(inl error)=>inl(SourceParallelPool.CheckFailure error)
 |SourceParallelCommit.Verdict(inr p)=>match CachedScheduledChecks.check mode(CachedInstallDriver.environment p)
   (CachedInstallDriver.pendingChecks p)jobs with
   |inl error=>inl(SourceParallelPool.CheckFailure error)
   |inr _=>inr(SourceIndex.environment(CachedInstallDriver.environment p))end end.
Theorem exact mode fuel pins missing ds hash parts jobs:0<parts->
 executed mode fuel pins missing ds hash parts jobs=
 SourceConstructedPool.checkResult(CachedInstallDriver.checkDecls(SourceRecordInstall.immediate mode fuel pins)mode ds).
Proof.
 intro Parts;unfold executed;rewrite(SourceConstructedParallel.exact mode fuel pins missing ds hash parts Parts).
 unfold CachedInstallDriver.checkDecls.
 destruct(CachedInstallDriver.install(SourceRecordInstall.immediate mode fuel pins)ds CachedInstallDriver.initial)as[error|p];[reflexivity|].
 rewrite CachedScheduledChecks.exact;destruct(CachedPending.walk mode(CachedInstallDriver.environment p)(CachedInstallDriver.pendingChecks p));reflexivity.
Qed.
Theorem accepted mode fuel pins missing ds hash parts jobs out:0<parts->
 executed mode fuel pins missing ds hash parts jobs=inr out->
 CachedInstallDriver.checkDecls(SourceRecordInstall.immediate mode fuel pins)mode ds=inr out.
Proof.
 intro Parts;rewrite(exact mode fuel pins missing ds hash parts jobs Parts).
 destruct(CachedInstallDriver.checkDecls(SourceRecordInstall.immediate mode fuel pins)mode ds)as[error|next];
 [discriminate|intro Equal;injection Equal;intro;subst;reflexivity].
Qed.
End SourceScheduledPool.
Print Assumptions SourceScheduledPool.exact.
Print Assumptions SourceScheduledPool.accepted.
