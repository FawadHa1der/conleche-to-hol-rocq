(** Foundation after the literal normal commit suffix. The accepted
    enclosing control derives the successful commit and false stop choice;
    they are no longer supplied independently. The final stopped state
    includes the actual optional counter read and fallible output.
    Primitive laws, pending checks, initialized prefix, all-task execution
    and native refinement retain the boundaries of the imported results. *)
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
From ConLeche Require Import SourceParallelPostCommitControl.
From ConLeche Require Import SourceParallelReadPostCommitFoundation.
From ConLeche Require Import SourcePoolMonitoredResults.
From ConLeche Require Import SourceCapableFoundation.
From ConLeche Require Import SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelPostCommitFoundation.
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
 programs prefix before reportBefore output after reportAfter calls installed jobs stride t0 choices trace rep:
 0<parts->SourceParallelRuntimeReadMachine.Trace SourceParallelRuntimeMixedLive.Value mode CoreKnot.checkFuel pins ds hash parts base gate installJobs
 (SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate installJobs installStride programs)prefix before->
 SourceParallelPostCommitControl.Run mode CoreKnot.checkFuel pins ds hash parts base gate installJobs owner installStride total times tStart tasks
 (SourcePromiseReportedProgram.run mode CoreKnot.checkFuel pins(SourcePublishedCommit.counters ds hash parts)ds)
 before reportBefore output after reportAfter calls(Normal(inr installed))->
 Runs(SourcePoolMonitoredResults.check mode(CachedInstallDriver.environment installed)(CachedInstallDriver.pendingChecks installed)
 jobs stride t0 choices)trace(Normal(Some(rep,inr tt)))->
 let env:=SourceIndex.environment(CachedInstallDriver.environment installed)in
 SourceParallelRuntimeCleanupTrace.stopped SourceParallelRuntimeMixedLive.Value after /\
 (exists model:EnvModel env,inhabited(SourceCapableFoundation.State C M H env model)) /\
 (forall ci,In ci(env_consts env)->cv_type(toConstantVal ci)=EConst falseName[]->False).
Proof.
 intros Parts Prefix Actual Checked.
 destruct(SourceParallelPostCommitControl.accepted mode CoreKnot.checkFuel pins ds hash parts base gate installJobs owner installStride total times tStart tasks
  _ before reportBefore output after reportAfter calls installed Actual)
 as[commitEvents[committed[stopped[tEnd[reportEvents[old[Commit[Stored[Stop Stopped]]]]]]]]].
 destruct(SourceParallelReadPostCommitFoundation.accepted C M H mode pins verified OccChoice TupleExt TreeMeta
  ds hash parts base gate installJobs owner installStride total(SourceParallelPostCommitIO.t0 times)
  programs prefix before commitEvents committed stopped calls installed jobs stride t0 choices trace rep
  Parts Prefix Commit Stop Checked)as[Before Sound].
 split;[exact Stopped|exact Sound].
Qed.
End Foundation.
End SourceParallelPostCommitFoundation.
