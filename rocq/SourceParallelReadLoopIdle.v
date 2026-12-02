(** The commit loop retains its own Idle worker phase on normal and
    exceptional return. Clock/output failures do not leave a resolver active. *)
From ConLeche Require Import Syntax SourceParallelRuntimeControlledLoop SourceParallelRuntimeControlledGet
 SourceParallelRuntimeControlledHeartbeat SourceParallelRuntimeControlledReport SourceParallelRuntimeLiveControl
 SourceParallelReadGetIdle SourceParallelReadTrace SourceParallelReadGetHistory SourceSerialHeartbeat
 SourceParallelCallerMachine SourceParallelRuntimeReadMachine SourceParallelRuntimeMixedLive
 SourcePromiseCallerScheduler SourcePromiseFineSchedulerExecution SourcePromiseFinePhase.
Unset Implicit Arguments.
Module SourceParallelReadLoopIdle.
Definition Idle owner s:=SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared
 (SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value s))owner=SourcePromiseFinePhase.Idle.
Lemma heartbeat ds stride position total d t0 owner before trace after result:
 SourceParallelRuntimeControlledHeartbeat.Call ds stride position total d t0 owner before trace after result->
 Idle owner before->Idle owner after.
Proof.
 unfold SourceParallelRuntimeControlledHeartbeat.Call;destruct(SourceSerialHeartbeat.due stride position).
 - intros(ms & ns & text & emitted & Report & Output & Events)Before;unfold Idle.
   rewrite(SourceParallelRuntimeLiveControl.caller SourceParallelRuntimeMixedLive.Value owner _ _ _ _ Report);exact Before.
 - intros[Same Rest]Before;subst after;exact Before.
Qed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner stride total t0:nat).
Theorem returned program before trace after calls result:
 SourceParallelRuntimeControlledLoop.Run mode fuel pins ds hash parts base gate jobs owner stride total t0 program before trace after calls result->
 forall installStride programs prefix,
 SourceParallelRuntimeReadMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate jobs installStride programs)prefix before->
 Idle owner before->Idle owner after.
Proof.
 intro Run;induction Run as[s result|key next before mid trace after answer calls result Get Rest IH|
 position d next before prefixIO mid suffix after calls result Report Rest IH|
 position d next before trace after error Report];intros installStride programs prefix Prefix Before.
 - exact Before.
 - destruct(SourceParallelReadGetHistory.actual mode fuel pins ds hash parts base gate jobs owner key installStride programs prefix before mid answer Prefix Get)as[visits Actual].
   destruct(SourceParallelReadTrace.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ Actual)as(joined & Initialized & _).
   apply(IH installStride programs joined Initialized).
   exact(SourceParallelReadGetIdle.returned mode fuel pins ds hash parts base gate jobs owner key installStride programs prefix before mid answer Prefix Get Before).
 - destruct(SourceParallelRuntimeControlledHeartbeat.actual mode fuel pins ds hash parts base gate jobs owner stride position total d t0 _ _ _ _ Report)as[visits Actual].
   pose proof(SourceParallelRuntimeReadMachine.included SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ Actual)as ReadActual.
   destruct(SourceParallelReadTrace.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ ReadActual)as(joined & Initialized & _).
   apply(IH installStride programs joined Initialized);eapply heartbeat;[exact Report|exact Before].
 - eapply heartbeat;[exact Report|exact Before].
Qed.
End Program.
End SourceParallelReadLoopIdle.
