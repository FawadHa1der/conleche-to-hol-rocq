(** Compose the commit's normal return with its subsequent stopWorkers
    call. The resolveAll choice follows the public verdict, including
    internal mispredictions. Surrounding report registration and clocks,
    task joins and native effects remain separate obligations. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceDiagnosticParallelCommit SourceParallelRuntimeCommitStopControl
 SourceParallelRuntimeControlledLoop SourceParallelReadLoopActual SourceParallelReadStopCleanup
 SourceParallelRuntimeStopControlCleanup SourceParallelReadTrace SourceParallelCallerMachine
 SourceParallelRuntimeReadMachine SourceParallelRuntimeMixedLive SourceParallelRuntimeCleanupTrace
 SourceParallelRuntimeCleanupState SourcePromiseSlots SourceDeferredPromiseLookup SourceIOEffects.
Import SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelReadPostCommit.
Definition resolveAll result:=match SourceDiagnosticParallelCommit.public result with inl _=>true|inr _=>false end.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs owner stride total t0:nat).
Theorem normal_loop program before events committed calls result:
 SourceParallelRuntimeCommitStopControl.Run mode fuel pins ds hash parts base gate jobs owner stride total t0
 program before events committed calls(Normal result)->
 SourceParallelRuntimeControlledLoop.Run mode fuel pins ds hash parts base gate jobs owner stride total t0
 program before events committed calls(Normal result).
Proof. intro Actual;inversion Actual;subst;assumption. Qed.
Theorem actual program before events committed after calls result installStride programs prefix:
 SourceParallelRuntimeReadMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate jobs installStride programs)prefix before->
 SourceParallelRuntimeCommitStopControl.Run mode fuel pins ds hash parts base gate jobs owner stride total t0
 program before events committed calls(Normal result)->
 SourceParallelRuntimeStopControlCleanup.Run SourceParallelRuntimeMixedLive.Value ds hash base gate jobs(resolveAll result)owner committed after->
 exists synced visits,
 SourceParallelRuntimeReadMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs before visits synced /\
 SourceParallelRuntimeCleanupTrace.Trace SourceParallelRuntimeMixedLive.Value synced after /\
 (resolveAll result=false->after=synced).
Proof.
 intros Prefix Caught Stop.
 destruct(SourceParallelReadLoopActual.actual mode fuel pins ds hash parts base gate jobs owner stride total t0
 program before events committed calls(Normal result)(normal_loop _ _ _ _ _ _ Caught)
 installStride programs prefix Prefix)as[first First].
 destruct(SourceParallelReadTrace.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
 _ _ _ Prefix _ _ First)as[joined[Initialized Members]].
 destruct(SourceParallelReadStopCleanup.actual SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
 installStride programs joined(resolveAll result)owner committed after Initialized Stop)as[synced[last[Last[Cleanup Same]]]].
 destruct(SourceParallelReadTrace.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
 _ _ _ First _ _ Last)as[visits[Trace InTrace]].
 exists synced,visits;split;[exact Trace|split;assumption].
Qed.
Theorem rejected_readable program before events committed after calls result error installStride programs prefix:
 SourceParallelRuntimeReadMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate jobs installStride programs)prefix before->
 SourceParallelRuntimeCommitStopControl.Run mode fuel pins ds hash parts base gate jobs owner stride total t0
 program before events committed calls(Normal result)->
 SourceDiagnosticParallelCommit.public result=inl error->
 SourceParallelRuntimeStopControlCleanup.Run SourceParallelRuntimeMixedLive.Value ds hash base gate jobs(resolveAll result)owner committed after->
 Forall(fun cell=>exists value,SourcePromiseSlots.read SourceDeferredPromiseLookup.Slot SourceDeferredPromiseLookup.empty cell=Some value)
 (SourceParallelRuntimeCleanupState.slots SourceParallelRuntimeMixedLive.Value after).
Proof.
 intros Prefix Caught Rejected Stop.
 destruct(SourceParallelReadLoopActual.actual mode fuel pins ds hash parts base gate jobs owner stride total t0
 program before events committed calls(Normal result)(normal_loop _ _ _ _ _ _ Caught)
 installStride programs prefix Prefix)as[first First].
 destruct(SourceParallelReadTrace.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
 _ _ _ Prefix _ _ First)as[joined[Initialized Members]].
 eapply SourceParallelReadStopCleanup.readable;[exact Initialized|].
 unfold resolveAll in Stop;rewrite Rejected in Stop;exact Stop.
Qed.
End Program.
End SourceParallelReadPostCommit.
