(** The commit program starts with its actual zero-valued caller cells,
    computes every value guard and executes its acquisitions. A successful
    result and final checks imply the constructed primitive foundation.
    Complete source effect lowering and external cleanup remain separate. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend HoleAcc NatWfChecks
 CoreKnot CachedInstallDriver SourcePromiseCommitInitial SourcePromiseCommitProgram SourcePromiseCommitInterpreter
 SourcePromiseCommitInterpreted SourcePromiseAcceptedFoundation SourcePublishedCommit SourceDiagnosticParallelCommit
 SourcePoolMonitoredResults SourceCapableFoundation SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourcePromiseInterpretedFoundation.
Local Opaque SourcePoolMonitoredResults.check CoreKnot.checkFuel.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
 (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem accepted ds hash parts base gate installJobs after answers installed jobs stride t0 choices trace rep:
 0<parts->
 SourcePromiseCommitInterpreter.Run mode CoreKnot.checkFuel pins ds hash parts base gate installJobs
 (SourcePromiseCommitProgram.run mode CoreKnot.checkFuel pins(SourcePublishedCommit.counters ds hash parts)ds)
 (SourcePromiseCommitInitial.initial ds hash base gate installJobs stride)after answers
 (SourceDiagnosticParallelCommit.Verdict(inr installed))->
 Runs(SourcePoolMonitoredResults.check mode(CachedInstallDriver.environment installed)(CachedInstallDriver.pendingChecks installed)
 jobs stride t0 choices)trace(Normal(Some(rep,inr tt)))->
 let env:=SourceIndex.SourceIndex.environment(CachedInstallDriver.environment installed)in
 (exists model:EnvModel env,inhabited(SourceCapableFoundation.State C M H env model)) /\
 (forall ci,In ci(env_consts env)->cv_type(toConstantVal ci)=EConst falseName[]->False).
Proof.
 intros Parts Commit Checked.
 destruct(SourcePromiseCommitInterpreted.accepted mode CoreKnot.checkFuel pins ds hash parts base gate installJobs
 (SourcePublishedCommit.counters ds hash parts)ds 0 0 0(SourceIndex.SourceIndex.make Env_empty)[]
 (SourcePromiseCommitInitial.initial ds hash base gate installJobs stride)after answers installed Commit)
 as[packets[Answers Accepted]].
 exact(SourcePromiseAcceptedFoundation.accepted C M H mode pins verified OccChoice TupleExt TreeMeta
 ds hash parts base gate installJobs(SourcePromiseCommitInitial.initial ds hash base gate installJobs stride)
 after packets installed jobs stride t0 choices trace rep Parts eq_refl Accepted Checked).
Qed.
End Foundation.
End SourcePromiseInterpretedFoundation.
