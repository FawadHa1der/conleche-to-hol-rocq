(** Literal ordering after commitLoop's catch in Driver/ParInstall.lean:
    nanoseconds, milliseconds, report registration, stopWorkers,
    milliseconds, optional counter read/write/flush, public verdict.
    Registration stores a program and performs no task wait. The references
    and stop call use their actual protocols. This source-level control
    still needs enclosing task creation/PCs and native task refinement. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax CachedInstallDriver SourceDriverDiagnostic
 SourceDiagnosticParallelCommit SourceParallelCommitCatchProgram SourceParallelTaskRegistration
 SourceParallelRuntimeStopControlCleanup SourceParallelRuntimeCleanupTrace
 SourceParallelPostCommitIO SourceParallelPostCommitCounterGet
 SourceParallelCallerMachine SourceParallelRuntimeMixedLive SourcePromiseReportedProgram
 SourceTypedRefProtocol SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelPostCommitControl.
Module R:=SourceParallelTaskRegistration.
Module D:=SourceParallelPostCommitIO.
Definition State:=SourceParallelCallerMachine.State SourceParallelRuntimeMixedLive.Value.
Definition ReportState:=SourceTypedRefProtocol.State R.Report unit.
Definition Result:=SourceDriverDiagnostic.Result CachedInstallDriver.Accumulator.
Definition resolveAll result:=match SourceDiagnosticParallelCommit.public result with inl _=>true|inr _=>false end.
Inductive Diagnostics times gate stride owner tE tF(value:Result):State->Trace->State->Outcome Result->Prop:=
 |disabled:forall before,stride=0->Diagnostics times gate stride owner tE tF value before[]before(Normal value)
 |enabled:forall before after counters events out,0<stride->
  SourceParallelPostCommitCounterGet.Call SourceParallelRuntimeMixedLive.Value owner before after counters->
  Runs(D.finish times gate tE tF counters value)events out->
  Diagnostics times gate stride owner tE tF value before events after out.
Theorem diagnostics_normal times gate stride owner tE tF value before events after returned:
 Diagnostics times gate stride owner tE tF value before events after(Normal returned)->returned=value.
Proof. intro Actual;inversion Actual;subst;[reflexivity|eapply D.normal;eassumption]. Qed.
Theorem diagnostics_stopped times gate stride owner tE tF value before events after out:
 Diagnostics times gate stride owner tE tF value before events after out->
 SourceParallelRuntimeCleanupTrace.stopped SourceParallelRuntimeMixedLive.Value before->
 SourceParallelRuntimeCleanupTrace.stopped SourceParallelRuntimeMixedLive.Value after.
Proof.
 intro Actual;inversion Actual;subst;intro Stopped;[exact Stopped|].
 eapply SourceParallelPostCommitCounterGet.stopped;[eassumption|exact Stopped].
Qed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs owner stride total:nat)(times:D.Times)(tStart:nat)(tasks:list nat).
Inductive Run(program:SourcePromiseReportedProgram.Program)(before:State)(reportBefore:ReportState):
 Trace->State->ReportState->list(nat*option SourcePromiseReportedProgram.V.P.Packet)->Outcome Result->Prop:=
 |failed:forall events after calls error,
  SourceParallelCommitCatchProgram.Run mode fuel pins ds hash parts base gate jobs owner stride total(D.t0 times)
   program before events after calls(Fault error)->
  Run program before reportBefore events after reportBefore calls(Fault error)
 |finished:forall commitEvents committed calls result tEnd tE tF reportEvents reportAfter old stopped events after out,
  SourceParallelCommitCatchProgram.Run mode fuel pins ds hash parts base gate jobs owner stride total(D.t0 times)
   program before commitEvents committed calls(Normal result)->
  R.setReport owner jobs tStart tEnd tasks reportBefore reportEvents reportAfter old->
  SourceParallelRuntimeStopControlCleanup.Run SourceParallelRuntimeMixedLive.Value ds hash base gate jobs
   (resolveAll result)owner committed stopped->
  Diagnostics times gate stride owner tE tF(SourceDiagnosticParallelCommit.public result)stopped events after out->
  Run program before reportBefore
   (commitEvents++Response MonoNanos(inr tEnd)::Response MonoMs(inr tE)::Response MonoMs(inr tF)::events)
   after reportAfter calls out.
Theorem accepted program before reportBefore events after reportAfter calls installed:
 Run program before reportBefore events after reportAfter calls(Normal(inr installed))->
 exists commitEvents committed stopped tEnd reportEvents old,
 SourceParallelCommitCatchProgram.Run mode fuel pins ds hash parts base gate jobs owner stride total(D.t0 times)
  program before commitEvents committed calls(Normal(SourceDiagnosticParallelCommit.Verdict(inr installed))) /\
 R.setReport owner jobs tStart tEnd tasks reportBefore reportEvents reportAfter old /\
 SourceParallelRuntimeStopControlCleanup.Run SourceParallelRuntimeMixedLive.Value ds hash base gate jobs false owner committed stopped /\
 SourceParallelRuntimeCleanupTrace.stopped SourceParallelRuntimeMixedLive.Value after.
Proof.
 intro Actual;inversion Actual;subst.
 match goal with
 |Tail:Diagnostics _ _ _ _ _ _ _ _ _ _ (Normal(inr installed))|-_=>
   pose proof(diagnostics_normal _ _ _ _ _ _ _ _ _ _ _ Tail)as Verdict;
   pose proof(diagnostics_stopped _ _ _ _ _ _ _ _ _ _ _ Tail)as Stays
 end.
 symmetry in Verdict;apply SourceDiagnosticParallelCommit.public_accepted in Verdict;subst result.
 eexists;eexists;eexists;eexists;eexists;eexists.
 split;[eassumption|split;[eassumption|split;[eassumption|]]].
 apply Stays;eapply SourceParallelRuntimeStopControlCleanup.stopped;eassumption.
Qed.
End Program.
End SourceParallelPostCommitControl.
