(** Primitive foundation after the actual normal commit catch and stop call.
    Surrounding report/clock placement and native lifecycle remain open.
    Soundness follows successful literal ordered commit and
    monitored pending checks. The actual commit run derives both runtime
    provenance and its packet vector even after locked worker reads. Initial preparation, all-worker task
    selection, the phase-B placement and cleanup/native effects remain open;
    primitive laws and metatheoretic hypotheses stay explicit. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend HoleAcc NatWfChecks
 CoreKnot SourceIndex CachedInstallDriver SourceParallelCallerMachine SourceParallelReadPacketHistory SourceParallelReadLoopCommit SourceParallelRuntimeControlledLoop SourceParallelCommitCatchProgram SourceParallelRuntimeStopControlCleanup SourceParallelRuntimeCleanupTrace SourcePromiseReportedProgram SourceParallelRuntimeReadMachine SourceParallelRuntimeMixedLive
 SourceDiagnosticPacketCommit SourceDiagnosticParallelCommit SourceDiagnosticParallelFoundation SourcePublishedCommit
 SourcePoolMonitoredResults SourceCapableFoundation SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelReadPostCommitFoundation.
Local Opaque SourcePoolMonitoredResults.check CoreKnot.checkFuel.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
 (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem accepted ds hash parts base gate installJobs owner installStride total initialTime programs prefix before output committed after calls installed jobs stride t0 choices trace rep:
 0<parts->SourceParallelRuntimeReadMachine.Trace SourceParallelRuntimeMixedLive.Value mode CoreKnot.checkFuel pins ds hash parts base gate installJobs
 (SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate installJobs installStride programs)prefix before->
 SourceParallelCommitCatchProgram.Run mode CoreKnot.checkFuel pins ds hash parts base gate installJobs owner installStride total initialTime
 (SourcePromiseReportedProgram.run mode CoreKnot.checkFuel pins(SourcePublishedCommit.counters ds hash parts)ds)
 before output committed calls(Normal(SourceDiagnosticParallelCommit.Verdict(inr installed)))->
 SourceParallelRuntimeStopControlCleanup.Run SourceParallelRuntimeMixedLive.Value ds hash base gate installJobs false owner committed after->
 Runs(SourcePoolMonitoredResults.check mode(CachedInstallDriver.environment installed)(CachedInstallDriver.pendingChecks installed)
 jobs stride t0 choices)trace(Normal(Some(rep,inr tt)))->
 let env:=SourceIndex.environment(CachedInstallDriver.environment installed)in
 SourceParallelRuntimeCleanupTrace.stopped SourceParallelRuntimeMixedLive.Value after /\
 (exists model:EnvModel env,inhabited(SourceCapableFoundation.State C M H env model)) /\
 (forall ci,In ci(env_consts env)->cv_type(toConstantVal ci)=EConst falseName[]->False).
Proof.
 intros Parts Prefix Caught Stop Checked.
 split;[exact(SourceParallelRuntimeStopControlCleanup.stopped SourceParallelRuntimeMixedLive.Value ds hash base gate installJobs false owner committed after Stop)|].
 assert(Loop:SourceParallelRuntimeControlledLoop.Run mode CoreKnot.checkFuel pins ds hash parts base gate installJobs owner installStride total initialTime
 (SourcePromiseReportedProgram.run mode CoreKnot.checkFuel pins(SourcePublishedCommit.counters ds hash parts)ds)
 before output committed calls(Normal(SourceDiagnosticParallelCommit.Verdict(inr installed)))).
 { inversion Caught;subst;assumption. }
 pose proof(SourceParallelReadLoopCommit.exact mode CoreKnot.checkFuel pins ds hash parts base gate installJobs owner installStride total initialTime
 installStride programs prefix before output committed calls installed Parts Prefix Loop)as Installed.
 exact(SourceDiagnosticParallelFoundation.accepted C M H mode pins verified OccChoice TupleExt TreeMeta
 ds hash parts _ _ _ installed jobs stride t0 choices trace rep Installed Checked).
Qed.
End Foundation.
End SourceParallelReadPostCommitFoundation.

