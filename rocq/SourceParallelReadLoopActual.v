(** The literal ordered commit program executes in the extended runtime,
    including earlier locked worker reads. The program relation is the
    original Report/Acquire control, not a supplied runtime certificate. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelRuntimeControlledLoop
 SourceParallelReadGetHistory SourceParallelRuntimeControlledHeartbeat
 SourceParallelCallerMachine SourceParallelRuntimeReadMachine
 SourceParallelRuntimeMixedLive SourceParallelReadTrace SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelReadLoopActual.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner stride total t0:nat).
Theorem actual program before trace after calls result:SourceParallelRuntimeControlledLoop.Run mode fuel pins ds hash parts base gate jobs owner stride total t0 program before trace after calls result->
 forall installStride programs prefix,
 SourceParallelRuntimeReadMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate jobs installStride programs)prefix before->
 exists visits,SourceParallelRuntimeReadMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intro Run;induction Run as[s result|key next before mid trace after answer calls result Get Rest IH|
 position d next before ioFirst mid ioLast after calls result Report Rest IH|
 position d next before trace after error Report];intros installStride programs prefix Prefix.
 - eexists;constructor.
 - destruct(SourceParallelReadGetHistory.actual mode fuel pins ds hash parts base gate jobs owner key installStride programs prefix before mid answer Prefix Get)as[first First].
   destruct(SourceParallelReadTrace.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ First)as(joined & Initialized & _).
   destruct(IH installStride programs joined Initialized)as[last Last].
   destruct(SourceParallelReadTrace.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ First _ _ Last)as(visits & Actual & _);exists visits;exact Actual.
 - destruct(SourceParallelRuntimeControlledHeartbeat.actual mode fuel pins ds hash parts base gate jobs owner stride position total d t0 _ _ _ _ Report)as[first Original].
   pose proof(SourceParallelRuntimeReadMachine.included SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ Original)as First.
   destruct(SourceParallelReadTrace.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ First)as(joined & Initialized & _).
   destruct(IH installStride programs joined Initialized)as[last Last].
   destruct(SourceParallelReadTrace.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ First _ _ Last)as(visits & Actual & _);exists visits;exact Actual.
 - destruct(SourceParallelRuntimeControlledHeartbeat.actual mode fuel pins ds hash parts base gate jobs owner stride position total d t0 _ _ _ _ Report)as[visits Original].
   exists visits;exact(SourceParallelRuntimeReadMachine.included SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ Original).
Qed.
End Program.
End SourceParallelReadLoopActual.
