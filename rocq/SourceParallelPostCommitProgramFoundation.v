(** The primitive foundation consumes execution of the literal mixed
    postcommit program. The macro-control certificate is derived by
    refinement, rather than supplied as an additional premise. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive.
From ConLeche Require Import SetTheory.
From ConLeche Require Import CoreBridge.
From ConLeche Require Import Access.
From ConLeche Require Import Syntax.
From ConLeche Require Import Denotes.
From ConLeche Require Import Semantics.
From ConLeche Require Import EnvExtend.
From ConLeche Require Import HoleAcc.
From ConLeche Require Import NatWfChecks.
From ConLeche Require Import CoreKnot.
From ConLeche Require Import SourceIndex.
From ConLeche Require Import CachedInstallDriver.
From ConLeche Require Import SourceParallelCallerMachine.
From ConLeche Require Import SourceParallelRuntimeReadMachine.
From ConLeche Require Import SourceParallelRuntimeMixedLive.
From ConLeche Require Import SourceParallelRuntimeCleanupTrace.
From ConLeche Require Import SourcePromiseReportedProgram.
From ConLeche Require Import SourcePublishedCommit.
From ConLeche Require Import SourceParallelPostCommitIO.
From ConLeche Require Import SourceParallelPostCommitProgram.
From ConLeche Require Import SourceParallelPostCommitProgramRefinement.
From ConLeche Require Import SourceParallelPostCommitFoundation.
From ConLeche Require Import SourcePoolMonitoredResults.
From ConLeche Require Import SourceCapableFoundation.
From ConLeche Require Import SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelPostCommitProgramFoundation.
Local Opaque SourcePoolMonitoredResults.check CoreKnot.checkFuel.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
 (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem accepted ds hash parts base gate installJobs owner installStride total times tStart tasks
 programs prefix before reportBefore events after reportAfter calls installed jobs stride t0 choices trace rep:
 0<parts->SourceParallelRuntimeReadMachine.Trace SourceParallelRuntimeMixedLive.Value mode CoreKnot.checkFuel pins ds hash parts base gate installJobs
 (SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate installJobs installStride programs)prefix before->
 SourceParallelPostCommitProgram.Run mode CoreKnot.checkFuel pins ds hash parts base gate installJobs owner installStride total(SourceParallelPostCommitIO.t0 times)
 (SourceParallelPostCommitProgram.whole times gate installJobs installStride tStart tasks
  (SourcePromiseReportedProgram.run mode CoreKnot.checkFuel pins(SourcePublishedCommit.counters ds hash parts)ds))
 before reportBefore events after reportAfter calls(Normal(inr installed))->
 Runs(SourcePoolMonitoredResults.check mode(CachedInstallDriver.environment installed)(CachedInstallDriver.pendingChecks installed)
 jobs stride t0 choices)trace(Normal(Some(rep,inr tt)))->
 let env:=SourceIndex.environment(CachedInstallDriver.environment installed)in
 SourceParallelRuntimeCleanupTrace.stopped SourceParallelRuntimeMixedLive.Value after /\
 (exists model:EnvModel env,inhabited(SourceCapableFoundation.State C M H env model)) /\
 (forall ci,In ci(env_consts env)->cv_type(toConstantVal ci)=EConst falseName[]->False).
Proof.
 intros Parts Prefix Actual Checked.
 pose proof(SourceParallelPostCommitProgramRefinement.actual mode CoreKnot.checkFuel pins ds hash parts base gate installJobs owner installStride total times tStart tasks
  _ before reportBefore events after reportAfter calls(Normal(inr installed))Actual)as Control.
 exact(SourceParallelPostCommitFoundation.accepted C M H mode pins verified OccChoice TupleExt TreeMeta
  ds hash parts base gate installJobs owner installStride total times tStart tasks programs prefix before reportBefore
  (SourceParallelPostCommitProgram.io events)after reportAfter calls installed jobs stride t0 choices trace rep
  Parts Prefix Control Checked).
Qed.
End Foundation.
End SourceParallelPostCommitProgramFoundation.
