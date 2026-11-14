(** Source driver acceptance after serial installation and pooled phase B.
    Replies carry exactly the source GroupChecked evidence; their concrete
    fresh-state constructors and runtime erasure are checked separately. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex CachedPending CachedInstallDriver CachedRecordEvidence CachedPoolResults CachedPoolExecution.
Import ListNotations.
Unset Implicit Arguments.
Module CachedPoolDriver.
Definition Replies mode:=forall fe pcs,list(list(nat*CachedRecordEvidence.Result mode fe pcs)).
Definition run immediate mode ds(replies:Replies mode):CachedPending.Result Env:=
 match CachedInstallDriver.install immediate ds CachedInstallDriver.initial with
 |inl err=>inl err|inr p=>match CachedPoolResults.collect mode(CachedInstallDriver.environment p)(CachedInstallDriver.pendingChecks p)
   (replies(CachedInstallDriver.environment p)(CachedInstallDriver.pendingChecks p))with
   |inl err=>inl err|inr _=>inr(SourceIndex.environment(CachedInstallDriver.environment p))end end.
Theorem accepted immediate mode ds replies out:run immediate mode ds replies=inr out->
 CachedInstallDriver.checkDecls immediate mode ds=inr out.
Proof.
 unfold run,CachedInstallDriver.checkDecls.
 destruct(CachedInstallDriver.install immediate ds CachedInstallDriver.initial)as[err|p]eqn:Installed;[discriminate|].
 destruct(CachedPoolResults.collect mode(CachedInstallDriver.environment p)(CachedInstallDriver.pendingChecks p)
   (replies(CachedInstallDriver.environment p)(CachedInstallDriver.pendingChecks p)))as[err|[]]eqn:Collected;[discriminate|].
 rewrite(CachedPoolResults.accepted mode _ _ _ Collected);trivial.
Qed.
Definition executed immediate mode ds streams:option(CachedPending.Result Env):=
 match CachedInstallDriver.install immediate ds CachedInstallDriver.initial with
 |inl err=>Some(inl err)|inr p=>match CachedPoolExecution.run mode(CachedInstallDriver.environment p)(CachedInstallDriver.pendingChecks p)streams with
   |None=>None|Some(inl err)=>Some(inl err)|Some(inr _)=>Some(inr(SourceIndex.environment(CachedInstallDriver.environment p)))end end.
Theorem executed_accepted immediate mode ds streams out:executed immediate mode ds streams=Some(inr out)->
 CachedInstallDriver.checkDecls immediate mode ds=inr out.
Proof.
 unfold executed,CachedInstallDriver.checkDecls.
 destruct(CachedInstallDriver.install immediate ds CachedInstallDriver.initial)as[err|p]eqn:Installed;[discriminate|].
 destruct(CachedPoolExecution.run mode(CachedInstallDriver.environment p)(CachedInstallDriver.pendingChecks p)streams)as[[err|[]]|]eqn:Executed;try discriminate.
 rewrite(CachedPoolExecution.accepted mode _ _ _ Executed);intro Accepted;inversion Accepted;reflexivity.
Qed.
End CachedPoolDriver.
Print Assumptions CachedPoolDriver.accepted.
Print Assumptions CachedPoolDriver.executed_accepted.
