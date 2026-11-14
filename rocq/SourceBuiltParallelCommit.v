(** Actual shard construction discharges base injectivity for the complete
    finite commit loop. The returned result is exactly the serial fold. *)
From ConLeche Require Import Syntax SourceBaseInsert SourceBaseBuilder SourceParallelCommit SourceParallelCommitCorrect
 SourceRecordInstall CachedInstallDriver.
Unset Implicit Arguments.
Module SourceBuiltParallelCommit.
Theorem run mode fuel pins missing ds hash predicted offs buckets
 (shards:list(SourceBaseBuilder.BuiltShard predicted offs buckets))slots vis replies result:
 SourceParallelCommit.run mode fuel pins missing ds hash(SourceBaseBuilder.buildBase predicted offs buckets shards)slots vis replies=
 SourceParallelCommit.Verdict result->
 CachedInstallDriver.install(SourceRecordInstall.immediate mode fuel pins)ds CachedInstallDriver.initial=result.
Proof.
 apply SourceParallelCommitCorrect.run_result;apply SourceBaseBuilder.built_base_injective.
Qed.
End SourceBuiltParallelCommit.
Print Assumptions SourceBuiltParallelCommit.run.
