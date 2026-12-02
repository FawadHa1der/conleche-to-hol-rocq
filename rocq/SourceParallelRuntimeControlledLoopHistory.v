(** Every packet consumed by the literal commit loop retains its meaning
    at a common later endpoint. Witnesses come from actual acquisition PCs;
    the loop does not assume a delivered packet vector. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelRuntimeControlledLoop SourceParallelRuntimeControlledGet
 SourceParallelRuntimeControlledGetLater SourceParallelRuntimeControlledHeartbeat SourceParallelRuntimeAppend
 SourceParallelRuntimeMachine SourceParallelRuntimeMixedLive SourceParallelCallerMachine SourceParallelCallerHistory
 SourcePromiseFineHistory SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelRuntimeControlledLoopHistory.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner stride total t0:nat).
Theorem received program before trace after calls result:
 SourceParallelRuntimeControlledLoop.Run mode fuel pins ds hash parts base gate jobs owner stride total t0 program before trace after calls result->
 forall installStride programs prefix tail final key packet,
 0<parts->key<length ds->
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate jobs installStride programs)prefix before->
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs after tail final->
 In(key,Some packet)calls->
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts(SourceParallelCallerHistory.promises SourceParallelRuntimeMixedLive.Value final)key.
Proof.
 intro Run;induction Run as[s result|index next before mid trace after answer calls result Get Rest IH|
 position d next before ioFirst mid ioLast after calls result Report Rest IH|
 position d next before trace after error Report];intros installStride programs prefix tail final key packet Parts Bound Prefix Later Member.
 - contradiction.
 - destruct(SourceParallelRuntimeControlledGet.actual mode fuel pins ds hash parts base gate jobs owner index installStride programs prefix before mid answer Prefix Get)as[first First].
   destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ First)as(joined & Initialized & _).
   destruct Member as[Equal|Member].
   + injection Equal as Index Answer;subst index answer.
     destruct(SourceParallelRuntimeControlledLoop.actual mode fuel pins ds hash parts base gate jobs owner stride total t0 _ _ _ _ _ _ Rest installStride programs joined Initialized)as[remaining Remaining].
     destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ Remaining _ _ Later)as[later[Continued _]].
     exact(SourceParallelRuntimeControlledGetLater.packet_exact mode fuel pins ds hash parts base gate jobs owner key installStride programs prefix before mid later final packet Parts Bound Prefix Get Continued).
   + exact(IH installStride programs joined tail final key packet Parts Bound Initialized Later Member).
 - destruct(SourceParallelRuntimeControlledHeartbeat.actual mode fuel pins ds hash parts base gate jobs owner stride position total d t0 _ _ _ _ Report)as[first First].
   destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ First)as(joined & Initialized & _).
   exact(IH installStride programs joined tail final key packet Parts Bound Initialized Later Member).
 - contradiction.
Qed.
End Program.
End SourceParallelRuntimeControlledLoopHistory.
Print Assumptions SourceParallelRuntimeControlledLoopHistory.received.
