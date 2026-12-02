(** Heartbeat control before the commit guard: two clock replies, the
    actual live-report read program, then stderr write and flush. Failed
    writes retain their emitted prefix and all preceding reference effects. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelRuntimeControlledReport SourceParallelInstallHeartbeat
 SourceSerialHeartbeat SourceIOEffects SourceProcessEffects SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeMixedLive SourceLiveMachine SourceLiveCommands.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelRuntimeControlledHeartbeat.
Definition Call ds stride position total d t0 owner before trace after result:=
 if SourceSerialHeartbeat.due stride position then exists ms ns text emitted,
 SourceParallelRuntimeControlledReport.Call owner ns(SourceParallelInstallHeartbeat.label ds)before after text /\
 Runs(SourceSerialHeartbeat.writeFlush(SourceParallelInstallHeartbeat.line position total d ms t0 text))emitted result /\
 trace=Response MonoMs(inr ms)::Response MonoNanos(inr ns)::emitted
 else after=before /\ trace=[] /\ result=Normal tt.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner:nat).
Theorem actual stride position total d t0 before trace after result:
 Call ds stride position total d t0 owner before trace after result->exists visits,
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 unfold Call;destruct(SourceSerialHeartbeat.due stride position).
 - intros(ms & ns & text & emitted & Report & Output & Events).
   exact(SourceParallelRuntimeControlledReport.actual mode fuel pins ds hash parts base gate jobs owner _ _ _ _ _ Report).
 - intros[Same _];subst after;eexists;constructor.
Qed.
Theorem complete installStride programs prefix before previous stride position total d t0(ms ns:nat):
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate jobs installStride programs)prefix before->
 SourceLiveMachine.actors SourceParallelRuntimeMixedLive.Value(SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value before)owner=
 SourceLiveMachine.Running SourceParallelRuntimeMixedLive.Value(SourceLiveCommands.Return previous)->
 exists trace after,Call ds stride position total d t0 owner before trace after(Normal tt).
Proof.
 intros Prefix Previous;unfold Call;destruct(SourceSerialHeartbeat.due stride position).
 - destruct(SourceParallelRuntimeControlledReport.complete mode fuel pins ds hash parts base gate jobs owner installStride programs prefix before previous ns(SourceParallelInstallHeartbeat.label ds)Prefix Previous)as[after[text Report]].
   exists(Response MonoMs(inr ms)::Response MonoNanos(inr ns)::
    [Response(UnitOp(SourceProcessEffects.WriteStderr(SourceParallelInstallHeartbeat.line position total d ms t0 text)))(inr tt);
     Response(UnitOp SourceProcessEffects.FlushStderr)(inr tt)]),after.
   exists ms,ns,text; eexists;split;[exact Report|split;[apply SourceParallelInstallHeartbeat.write_normal|reflexivity]].
 - exists[],before;repeat split;reflexivity.
Qed.
End Program.
End SourceParallelRuntimeControlledHeartbeat.
Print Assumptions SourceParallelRuntimeControlledHeartbeat.actual.
Print Assumptions SourceParallelRuntimeControlledHeartbeat.complete.
