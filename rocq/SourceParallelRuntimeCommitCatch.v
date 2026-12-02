(** The literal parInstall try/catch block. A normal commit value leaves
    this block unchanged; a heartbeat IO fault runs stopWorkers true and
    then rethrows the same error. Clocks/report installation and the normal
    stopWorkers call occur after this block and remain separate controls. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeMixedLive SourceParallelRuntimeControlledLoop SourceParallelRuntimeControlledStopWorkers
 SourceParallelRuntimeControlledStopSync SourceParallelRuntimeCleanupTrace SourceParallelRuntimeAppend
 SourcePromiseReportedProgram SourceIOEffects SourceProcessEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelRuntimeCommitCatch.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs owner stride total t0:nat).
Inductive Run(program:SourcePromiseReportedProgram.Program):
 SourceParallelCallerMachine.State SourceParallelRuntimeMixedLive.Value->SourceIOEffects.Trace->
 SourceParallelCallerMachine.State SourceParallelRuntimeMixedLive.Value->
 list(nat*option SourcePromiseReportedProgram.V.P.Packet)->
 SourceIOEffects.Outcome SourcePromiseReportedProgram.V.O.Outcome->Prop:=
 |normal:forall before events after calls result,
   SourceParallelRuntimeControlledLoop.Run mode fuel pins ds hash parts base gate jobs owner stride total t0
    program before events after calls(Normal result)->Run program before events after calls(Normal result)
 |caught:forall before events failed after calls error,
   SourceParallelRuntimeControlledLoop.Run mode fuel pins ds hash parts base gate jobs owner stride total t0
    program before events failed calls(Fault error)->
   SourceParallelRuntimeControlledStopWorkers.Run SourceParallelRuntimeMixedLive.Value true owner failed after->
   Run program before events after calls(Fault error).
Theorem normal_inv program before events after calls result:
 Run program before events after calls(Normal result)->
 SourceParallelRuntimeControlledLoop.Run mode fuel pins ds hash parts base gate jobs owner stride total t0
  program before events after calls(Normal result).
Proof. intro Actual;inversion Actual;subst;assumption. Qed.
Theorem fault_inv program before events after calls error:
 Run program before events after calls(Fault error)->exists failed,
 SourceParallelRuntimeControlledLoop.Run mode fuel pins ds hash parts base gate jobs owner stride total t0
  program before events failed calls(Fault error) /\
 SourceParallelRuntimeControlledStopWorkers.Run SourceParallelRuntimeMixedLive.Value true owner failed after.
Proof. intro Actual;inversion Actual;subst;eexists;split;eassumption. Qed.
Theorem fault_stopped program before events after calls error:
 Run program before events after calls(Fault error)->
 SourceParallelRuntimeCleanupTrace.stopped SourceParallelRuntimeMixedLive.Value after.
Proof.
 intro Actual;destruct(fault_inv _ _ _ _ _ _ Actual)as[failed[Loop Stop]].
 exact(SourceParallelRuntimeControlledStopWorkers.stopped SourceParallelRuntimeMixedLive.Value true owner failed after Stop).
Qed.
Theorem actual program before events after calls result:
 Run program before events after calls result->forall installStride programs prefix,
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate jobs installStride programs)prefix before->
 exists synced visits,
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs before visits synced /\
 SourceParallelRuntimeCleanupTrace.Trace SourceParallelRuntimeMixedLive.Value synced after.
Proof.
 intro Actual;destruct Actual as[before events after calls result Loop|before events failed after calls error Loop Stop];
  intros installStride programs prefix Prefix.
 - destruct(SourceParallelRuntimeControlledLoop.actual mode fuel pins ds hash parts base gate jobs owner stride total t0
    program before events after calls(Normal result)Loop installStride programs prefix Prefix)as[visits Trace].
   exists after,visits;split;[exact Trace|constructor].
 - destruct(SourceParallelRuntimeControlledLoop.actual mode fuel pins ds hash parts base gate jobs owner stride total t0
    program before events failed calls(Fault error)Loop installStride programs prefix Prefix)as[first First].
   destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
    _ _ _ Prefix _ _ First)as(joined & Initialized & _).
   destruct(SourceParallelRuntimeControlledStopWorkers.actual SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
    installStride programs joined true owner failed after Initialized Stop)as[synced[last[Last[Cleanup Same]]]].
   destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
    _ _ _ First _ _ Last)as(visits & Trace & _).
   exists synced,visits;split;assumption.
Qed.
End Program.
End SourceParallelRuntimeCommitCatch.
Print Assumptions SourceParallelRuntimeCommitCatch.normal_inv.
Print Assumptions SourceParallelRuntimeCommitCatch.fault_stopped.
Print Assumptions SourceParallelRuntimeCommitCatch.actual.
