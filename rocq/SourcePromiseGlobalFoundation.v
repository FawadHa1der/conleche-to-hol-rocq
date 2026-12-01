(** Packets obtained by literal caller branches along one initialized
    value-level global execution connect commit and final checks to
    the constructed primitive foundation. No per-caller worker-history
    premise is needed. Full scheduler/native refinement remains open. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend HoleAcc NatWfChecks
 CoreKnot SourceIndex CachedInstallDriver SourcePromiseGlobalExecution SourcePromiseGlobalCaller
 SourcePromiseCallerFoundation SourcePublishedCommit SourceDiagnosticPacketCommit SourceDiagnosticParallelCommit
 SourcePoolMonitoredResults SourceCapableFoundation SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourcePromiseGlobalFoundation.
Module G:=SourcePromiseGlobalExecution.
Local Opaque SourcePoolMonitoredResults.check CoreKnot.checkFuel.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
 (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem accepted ds hash parts base gate installJobs n visits final packets installed jobs stride t0 choices trace rep:
 0<parts->G.Trace mode CoreKnot.checkFuel pins ds hash parts(G.initial n)visits final->
 SourcePromiseGlobalCaller.Delivered mode CoreKnot.checkFuel pins ds hash parts base gate installJobs visits packets->
 SourceDiagnosticPacketCommit.run mode CoreKnot.checkFuel pins ds(SourcePublishedCommit.counters ds hash parts)packets=
 SourceDiagnosticParallelCommit.Verdict(inr installed)->
 Runs(SourcePoolMonitoredResults.check mode(CachedInstallDriver.environment installed)(CachedInstallDriver.pendingChecks installed)
 jobs stride t0 choices)trace(Normal(Some(rep,inr tt)))->
 let env:=SourceIndex.environment(CachedInstallDriver.environment installed)in
 (exists model:EnvModel env,inhabited(SourceCapableFoundation.State C M H env model)) /\
 (forall ci,In ci(env_consts env)->cv_type(toConstantVal ci)=EConst falseName[]->False).
Proof.
 intros Parts Global Calls Installed Checked.
 exact(SourcePromiseCallerFoundation.accepted C M H mode pins verified OccChoice TupleExt TreeMeta
 ds hash parts base gate installJobs(G.promises final)packets installed jobs stride t0 choices trace rep Parts
 (SourcePromiseGlobalCaller.delivered mode CoreKnot.checkFuel pins ds hash parts base gate installJobs n visits final packets Global Calls)
 Installed Checked).
Qed.
End Foundation.
End SourcePromiseGlobalFoundation.
