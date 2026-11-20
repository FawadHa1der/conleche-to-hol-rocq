(** Constructed logical installation followed by actual finite phase-B
    worker execution, merge and ordered collection. *)
From ConLeche Require Import Syntax CachedInstallDriver CachedPoolDriver CachedPoolExecution SourceParallelPool
 SourceRecordInstall SourcePredictionLookup SourcePublishedCommit SourceConstructedSlots SourceConstructedParallel.
Unset Implicit Arguments.
Module SourceConstructedPool.
Definition executed mode fuel pins missing ds hash parts streams:=
 SourceParallelPool.executed mode fuel pins missing ds hash(SourcePredictionLookup.actual ds hash parts)
 (SourceConstructedSlots.all mode fuel pins missing ds hash parts)
 (SourcePublishedCommit.counters ds hash parts)(SourceConstructedParallel.replies ds)streams.
Definition checkResult(r:CachedPending.CachedPending.Result Env):SourceParallelPool.Failure+Env:=
 match r with inl e=>inl(SourceParallelPool.CheckFailure e)|inr out=>inr out end.
Theorem exact mode fuel pins missing ds hash parts streams:0<parts->
 executed mode fuel pins missing ds hash parts streams=
 option_map checkResult(CachedPoolDriver.executed(SourceRecordInstall.immediate mode fuel pins)mode ds streams).
Proof.
 intro Parts;unfold executed,SourceParallelPool.executed.
 fold(SourceConstructedParallel.run mode fuel pins missing ds hash parts).
 rewrite(SourceConstructedParallel.exact mode fuel pins missing ds hash parts Parts).
 unfold CachedPoolDriver.executed.
 destruct(CachedInstallDriver.install(SourceRecordInstall.immediate mode fuel pins)ds CachedInstallDriver.initial)
 as[err|p];[reflexivity|].
 destruct(CachedPoolExecution.run mode(CachedInstallDriver.environment p)(CachedInstallDriver.pendingChecks p)streams)
 as[[err|[]]|];reflexivity.
Qed.
Theorem accepted mode fuel pins missing ds hash parts streams out:0<parts->
 executed mode fuel pins missing ds hash parts streams=Some(inr out)->
 CachedInstallDriver.checkDecls(SourceRecordInstall.immediate mode fuel pins)mode ds=inr out.
Proof.
 intro Parts;rewrite(exact mode fuel pins missing ds hash parts streams Parts).
 destruct(CachedPoolDriver.executed(SourceRecordInstall.immediate mode fuel pins)mode ds streams)as[[err|next]|]eqn:Run;
 try discriminate.
 intro Accepted;injection Accepted;intro;subst next;exact(CachedPoolDriver.executed_accepted _ _ _ _ _ Run).
Qed.
End SourceConstructedPool.
Print Assumptions SourceConstructedPool.exact.
Print Assumptions SourceConstructedPool.accepted.
