(** One initialized accepting commit execution constructs its own
    ordered packet vector, actual acquisition receipts and shared trace.
    Together with final checks it reaches the primitive foundation.
    Rejection/reporting/cleanup and full native control refinement remain. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend HoleAcc NatWfChecks
 CoreKnot SourceIndex CachedInstallDriver SourcePromiseGlobalExecution SourcePromiseGlobalCaller
 SourcePromiseSchedulerExecution SourcePromiseFullCaller SourcePromisePacketFoundation SourceParallelInstallBody
 SourcePromiseCommitState SourcePromiseAcceptedCommit SourcePromiseAcceptedFold SourcePromiseAcceptedDelivered SourcePromiseFullFoundation
 SourcePromiseCallerFoundation SourcePublishedCommit SourceDiagnosticPacketCommit SourceDiagnosticParallelCommit
 SourcePoolMonitoredResults SourceCapableFoundation SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourcePromiseAcceptedFoundation.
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
Theorem accepted ds hash parts base gate installJobs before after packets installed jobs stride t0 choices trace rep:
 0<parts->SourcePromiseCommitState.shared before=S.initial ds hash base gate installJobs->
 SourcePromiseAcceptedCommit.Run mode CoreKnot.checkFuel pins ds hash parts base gate installJobs
 (SourcePublishedCommit.counters ds hash parts)ds 0 0 0(SourceIndex.make Env_empty)[]before after packets installed->
 Runs(SourcePoolMonitoredResults.check mode(CachedInstallDriver.environment installed)(CachedInstallDriver.pendingChecks installed)
 jobs stride t0 choices)trace(Normal(Some(rep,inr tt)))->
 let env:=SourceIndex.environment(CachedInstallDriver.environment installed)in
 (exists model:EnvModel env,inhabited(SourceCapableFoundation.State C M H env model)) /\
 (forall ci,In ci(env_consts env)->cv_type(toConstantVal ci)=EConst falseName[]->False).
Proof.
 intros Parts Initial Commit Checked.
 destruct(SourcePromiseAcceptedDelivered.initialized mode CoreKnot.checkFuel pins ds hash parts base gate installJobs
 (SourcePublishedCommit.counters ds hash parts)before after packets installed Initial Commit)as[visits[Shared Delivered]].
 pose proof(SourcePromiseAcceptedFold.run mode CoreKnot.checkFuel pins ds hash parts base gate installJobs
 (SourcePublishedCommit.counters ds hash parts)before after packets installed Commit)as Installed.
 exact(SourcePromiseFullFoundation.accepted C M H mode pins verified OccChoice TupleExt TreeMeta
 ds hash parts base gate installJobs visits(SourcePromiseCommitState.shared after)
 (map(@Some SourceDiagnosticInstallPacket.SourceDiagnosticInstallPacket.Packet)packets)installed jobs stride t0 choices trace rep
 Parts Shared Delivered Installed Checked).
Qed.
End Foundation.
End SourcePromiseAcceptedFoundation.
