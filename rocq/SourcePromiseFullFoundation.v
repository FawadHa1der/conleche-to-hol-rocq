(** Complete actual acquisition, including the finite literal waitDone
    loop, supplies receipts for commit and the constructed foundation.
    Full driver control-order embedding and native refinement remain. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend HoleAcc NatWfChecks
 CoreKnot SourceIndex CachedInstallDriver SourcePromiseGlobalExecution SourcePromiseGlobalCaller
 SourcePromiseSchedulerExecution SourcePromiseFullCaller SourcePromisePacketFoundation SourceParallelInstallBody
 SourcePromiseCallerFoundation SourcePublishedCommit SourceDiagnosticPacketCommit SourceDiagnosticParallelCommit
 SourcePoolMonitoredResults SourceCapableFoundation SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourcePromiseFullFoundation.
Module S:=SourcePromiseSchedulerExecution.
Local Opaque SourcePoolMonitoredResults.check CoreKnot.checkFuel.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
 (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem accepted ds hash parts base gate installJobs visits final packets installed jobs stride t0 choices trace rep:
 0<parts->S.Trace mode CoreKnot.checkFuel pins ds hash parts base gate installJobs(S.initial ds hash base gate installJobs)visits final->
 SourcePromiseFullCaller.Delivered mode CoreKnot.checkFuel pins ds hash parts base gate installJobs visits packets->
 SourceDiagnosticPacketCommit.run mode CoreKnot.checkFuel pins ds(SourcePublishedCommit.counters ds hash parts)packets=
 SourceDiagnosticParallelCommit.Verdict(inr installed)->
 Runs(SourcePoolMonitoredResults.check mode(CachedInstallDriver.environment installed)(CachedInstallDriver.pendingChecks installed)
 jobs stride t0 choices)trace(Normal(Some(rep,inr tt)))->
 let env:=SourceIndex.environment(CachedInstallDriver.environment installed)in
 (exists model:EnvModel env,inhabited(SourceCapableFoundation.State C M H env model)) /\
 (forall ci,In ci(env_consts env)->cv_type(toConstantVal ci)=EConst falseName[]->False).
Proof.
 intros Parts Shared Calls Installed Checked.
 exact(SourcePromisePacketFoundation.accepted C M H mode pins verified OccChoice TupleExt TreeMeta
 ds hash parts base gate installJobs(SourceParallelInstallBody.promises(S.body final))packets installed jobs stride t0 choices trace rep
 Parts(SourcePromiseFullCaller.receipts mode CoreKnot.checkFuel pins ds hash parts base gate installJobs
 visits final packets Shared Calls)Installed Checked).
Qed.
End Foundation.
End SourcePromiseFullFoundation.
