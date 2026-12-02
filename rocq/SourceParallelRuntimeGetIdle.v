(** All three literal acquisition branches preserve an Idle commit worker:
    observed results and waiting retain its phase, self-install resets it. *)
From ConLeche Require Import Syntax SourceParallelRuntimeControlledGet SourceParallelRuntimeControlledAcquire
 SourceParallelRuntimeAcquireOrigin SourceParallelRuntimeCommitIdle SourcePromiseAcquirePhase SourceParallelRuntimeWaitPhase
 SourceParallelRuntimeControlledWait SourceParallelCallerMachine SourceParallelRuntimeMachine SourceParallelRuntimeMixedLive
 SourcePromiseCallerScheduler SourcePromiseFineSchedulerExecution SourcePromiseFinePhase SourcePromiseAcquirePrelude.
Unset Implicit Arguments.
Module SourceParallelRuntimeGetIdle.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Definition Idle s:=SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared
 (SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value s))owner=SourcePromiseFinePhase.Idle.
Theorem returned stride programs prefix before after answer:
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate jobs stride programs)prefix before->
 SourceParallelRuntimeControlledGet.Executed mode fuel pins ds hash parts base gate jobs owner key before after answer->Idle before->Idle after.
Proof.
 intros Prefix(acquired & choice & [Acquire Attached] & Branch)Before.
 assert(Acquired:Idle acquired).
 { exact(eq_trans(SourcePromiseAcquirePhase.history mode fuel pins ds hash parts base gate jobs owner key _ _ Acquire)Before). }
 destruct choice as[packet| |].
 - destruct Branch as[Same Answer];subst after;exact Acquired.
 - destruct Branch as[packet[Installed Answer]].
   destruct(SourceParallelRuntimeAcquireOrigin.self SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner key stride programs prefix before acquired Prefix Acquire)
   as(originPrefix & origin & OriginPrefix & Take).
   exact(SourceParallelRuntimeCommitIdle.returned mode fuel pins ds hash parts base gate jobs owner key origin acquired after packet
    (SourceParallelRuntimeMachine.callers SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ OriginPrefix)Take Installed).
 - destruct Branch as[visits Wait].
   exact(eq_trans(SourceParallelRuntimeWaitPhase.history SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner key _ _ _ Wait)Acquired).
Qed.
End Program.
End SourceParallelRuntimeGetIdle.
Print Assumptions SourceParallelRuntimeGetIdle.returned.
