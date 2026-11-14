(** The complete finite phase-A commit loop followed by actual finite
    phase-B workers, indexed merge and ordered checking. Mispredictions
    and incomplete pool observations remain explicit outcomes. *)
From ConLeche Require Import Syntax SourceIndex SourceDeferredBase SourceParallelCommit SourceParallelCommitCorrect
 SourceRecordInstall CachedInstallDriver CachedPending CachedPoolExecution.
Unset Implicit Arguments.
Module SourceParallelPool.
Inductive Failure:=PredictionFailure(k i:nat)(reason:SourceParallelCommit.Mismatch)
 |CheckFailure(reason:CachedPending.Failure).
Definition executed mode fuel pins missing ds hash B slots vis replies streams:option(Failure+Env):=
 match SourceParallelCommit.run mode fuel pins missing ds hash B slots vis replies with
 |SourceParallelCommit.Mispredicted k i why=>Some(inl(PredictionFailure k i why))
 |SourceParallelCommit.Verdict(inl err)=>Some(inl(CheckFailure err))
 |SourceParallelCommit.Verdict(inr p)=>match CachedPoolExecution.run mode(CachedInstallDriver.environment p)
   (CachedInstallDriver.pendingChecks p)streams with
   |None=>None|Some(inl err)=>Some(inl(CheckFailure err))
   |Some(inr _)=>Some(inr(SourceIndex.environment(CachedInstallDriver.environment p)))end end.
Theorem accepted mode fuel pins missing ds hash B slots vis replies streams out:
 SourceDeferredBase.BaseInj hash B->executed mode fuel pins missing ds hash B slots vis replies streams=Some(inr out)->
 CachedInstallDriver.checkDecls(SourceRecordInstall.immediate mode fuel pins)mode ds=inr out.
Proof.
 intros Injective Accepted;unfold executed in Accepted.
 destruct(SourceParallelCommit.run mode fuel pins missing ds hash B slots vis replies)as[[err|p]|k i why]eqn:Installed;try discriminate.
 destruct(CachedPoolExecution.run mode(CachedInstallDriver.environment p)(CachedInstallDriver.pendingChecks p)streams)as[[err|[]]|]eqn:Checked;try discriminate.
 injection Accepted;intro;subst out;unfold CachedInstallDriver.checkDecls.
 rewrite(SourceParallelCommitCorrect.run_result mode fuel pins missing ds hash B slots vis replies Injective _ Installed),
 (CachedPoolExecution.accepted mode _ _ _ Checked);reflexivity.
Qed.
End SourceParallelPool.
Print Assumptions SourceParallelPool.accepted.
