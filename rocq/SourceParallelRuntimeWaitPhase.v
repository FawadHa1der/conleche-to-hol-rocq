(** waitDone keeps the waiting caller's worker phase. Foreign interleaving
    is restricted by its actual existing exclusion guard. *)
From ConLeche Require Import Syntax SourceParallelRuntimeControlledWait SourceParallelCallerMachine
 SourcePromiseCallerScheduler SourcePromiseFineSchedulerExecution SourcePromiseRecordCallerState.
Unset Implicit Arguments.
Module SourceParallelRuntimeWaitPhase.
Section Result.
Context(T:Type).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Definition phase s:=SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared
 (SourceParallelCallerMachine.caller T(SourceParallelRuntimeControlledWait.machine T s)))owner.
Theorem one before after:SourceParallelRuntimeControlledWait.Step T mode fuel pins ds hash parts base gate jobs owner key before after->phase after=phase before.
Proof.
 intro Run;destruct Run;try reflexivity.
 - destruct answer;exact(SourcePromiseRecordCallerState.phase mode fuel pins ds hash parts base gate jobs owner key _ _ H).
 - destruct answer;exact(SourcePromiseRecordCallerState.phase mode fuel pins ds hash parts base gate jobs owner key _ _ H).
 - destruct H2 as[Same|Foreign].
   + change(SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared out)owner=
     SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T s))owner);rewrite Same;reflexivity.
   + exact(SourcePromiseRecordCallerState.foreign_phase mode fuel pins ds hash parts base gate jobs owner _ _ Foreign).
Qed.
Theorem history before visits after:SourceParallelRuntimeControlledWait.Runs T mode fuel pins ds hash parts base gate jobs owner key before visits after->phase after=phase before.
Proof. intro Run;induction Run;[reflexivity|rewrite IHRun;eapply one;exact H]. Qed.
End Program.
End Result.
End SourceParallelRuntimeWaitPhase.
Print Assumptions SourceParallelRuntimeWaitPhase.history.
