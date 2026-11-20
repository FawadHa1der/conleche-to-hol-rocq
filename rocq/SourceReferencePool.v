(** Normal operational runs of the pool execute every worker and reference
    response internally. No precomputed worker results are inputs. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex CachedInstallDriver CachedPending SourceParallelCommit SourceParallelPool
 SourceConstructedParallel SourceScheduledPool CachedScheduledChecks CachedPoolReferences CachedPoolReferenceCollected.
Unset Implicit Arguments.
Module SourceReferencePool.
Definition verdict fe(r:CachedPending.Result unit):SourceParallelPool.Failure+Env:=match r with
 |inl error=>inl(SourceParallelPool.CheckFailure error)|inr _=>inr(SourceIndex.environment fe)end.
Definition run mode fuel pins missing ds hash parts jobs(outcome:SourceParallelPool.Failure+Env):Prop:=
 match SourceConstructedParallel.run mode fuel pins missing ds hash parts with
 |SourceParallelCommit.Mispredicted k i why=>outcome=inl(SourceParallelPool.PredictionFailure k i why)
 |SourceParallelCommit.Verdict(inl error)=>outcome=inl(SourceParallelPool.CheckFailure error)
 |SourceParallelCommit.Verdict(inr p)=>
   let pcs:=CachedInstallDriver.pendingChecks p in
   exists out,CachedPoolReferences.Runs mode(CachedInstallDriver.environment p)pcs
     (CachedPoolReferences.initial(CachedScheduledChecks.count jobs(length pcs))(length pcs))out /\
   CachedPoolReferences.finished out=true /\
   outcome=verdict(CachedInstallDriver.environment p)(CachedPoolReferenceCollected.collect pcs out)end.
Theorem exact mode fuel pins missing ds hash parts jobs outcome:
 run mode fuel pins missing ds hash parts jobs outcome->SourceScheduledPool.executed mode fuel pins missing ds hash parts jobs=outcome.
Proof.
 unfold run,SourceScheduledPool.executed.
 destruct(SourceConstructedParallel.run mode fuel pins missing ds hash parts)as[[error|p]|k i why];try(intro Equal;symmetry;exact Equal).
 intros[out[Trace[Finished Result]]].
 rewrite(CachedPoolReferenceCollected.exact mode(CachedInstallDriver.environment p)(CachedInstallDriver.pendingChecks p)
   (CachedScheduledChecks.count jobs(length(CachedInstallDriver.pendingChecks p)))out
   (CachedScheduledChecks.positive jobs(length(CachedInstallDriver.pendingChecks p)))Trace Finished)in Result.
 rewrite CachedScheduledChecks.exact;exact(eq_sym Result).
Qed.
End SourceReferencePool.
Print Assumptions SourceReferencePool.exact.
