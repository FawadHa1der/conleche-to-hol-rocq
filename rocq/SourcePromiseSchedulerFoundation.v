(** Actual worker, scheduler, commit-wait and mutex effects project to
    the initialized global execution. Caller endpoint matching and its
    histories are derived before commit and the constructed foundation.
    Complete source control-order and native refinement remain open. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend HoleAcc NatWfChecks
 CoreKnot SourceIndex CachedInstallDriver SourcePromiseGlobalExecution SourcePromiseGlobalCaller
 SourcePromiseSchedulerExecution SourcePromiseSchedulerTrace SourcePromiseSchedulerCaller SourcePromiseGlobalFoundation
 SourcePromiseCallerFoundation SourcePublishedCommit SourceDiagnosticPacketCommit SourceDiagnosticParallelCommit
 SourcePoolMonitoredResults SourceCapableFoundation SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourcePromiseSchedulerFoundation.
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
 SourcePromiseSchedulerCaller.Delivered mode CoreKnot.checkFuel pins ds hash parts base gate installJobs visits packets->
 SourceDiagnosticPacketCommit.run mode CoreKnot.checkFuel pins ds(SourcePublishedCommit.counters ds hash parts)packets=
 SourceDiagnosticParallelCommit.Verdict(inr installed)->
 Runs(SourcePoolMonitoredResults.check mode(CachedInstallDriver.environment installed)(CachedInstallDriver.pendingChecks installed)
 jobs stride t0 choices)trace(Normal(Some(rep,inr tt)))->
 let env:=SourceIndex.environment(CachedInstallDriver.environment installed)in
 (exists model:EnvModel env,inhabited(SourceCapableFoundation.State C M H env model)) /\
 (forall ci,In ci(env_consts env)->cv_type(toConstantVal ci)=EConst falseName[]->False).
Proof.
 intros Parts Shared Calls Installed Checked.
 destruct(SourcePromiseSchedulerTrace.initialized mode CoreKnot.checkFuel pins ds hash parts base gate installJobs
 visits final Shared)as[actual[Global Visits]].
 exact(SourcePromiseGlobalFoundation.accepted C M H mode pins verified OccChoice TupleExt TreeMeta
 ds hash parts base gate installJobs(length ds)actual(S.project final)packets installed jobs stride t0 choices trace rep
 Parts Global(SourcePromiseSchedulerCaller.delivered mode CoreKnot.checkFuel pins ds hash parts base gate installJobs
 visits actual packets Visits Calls)Installed Checked).
Qed.
End Foundation.
End SourcePromiseSchedulerFoundation.
