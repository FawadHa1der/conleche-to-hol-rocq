(** A reached worker-ready value has the computed checker meaning after
    arbitrary actual extended-runtime prefixes and later interleavings.
    This result uses the executed query history; it does not require every
    earlier promise to have been resolved before the worker started. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelRuntimeReadMachine SourceParallelCallerMachine
 SourceParallelReadGlobalTrace SourceParallelReadEvaluation SourcePromiseCallerScheduler
 SourcePromiseFineSchedulerExecution SourceParallelInstallBody SourcePromiseFinePhase
 SourcePromiseFineInvariant SourcePromiseFineGlobalTrace SourcePromiseFineHistory SourcePromiseWorkerPacket.
Unset Implicit Arguments.
Module SourceParallelReadReadyResult.
Module R:=SourceParallelRuntimeReadMachine.
Module M:=SourceParallelCallerMachine.
Module G:=SourceParallelReadGlobalTrace.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem exact stride programs prefix received suffix final owner key packet:
 0<parts->
 R.Trace T mode fuel pins ds hash parts base gate jobs(M.initial T ds hash base gate jobs stride programs)prefix received->
 R.Trace T mode fuel pins ds hash parts base gate jobs received suffix final->
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(M.caller T received))owner=SourcePromiseFinePhase.Ready key packet->
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts
 (SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(M.caller T final))))key.
Proof.
 intros Parts Prefix Suffix Ready.
 pose proof(SourceParallelReadEvaluation.initialized T mode fuel pins ds hash parts base gate jobs stride programs prefix received Prefix owner)as Executed.
 rewrite Ready in Executed.
 destruct(G.projected T mode fuel pins ds hash parts base gate jobs received suffix final Suffix)as[later[Global Members]].
 pose proof(SourcePromiseFineGlobalTrace.progress mode fuel pins ds hash parts _ _ _ Global)as Progress.
 eapply SourcePromiseFineHistory.computed;[exact Parts|].
 destruct Executed as(start & checked & Worker & Earlier).
 exists start,checked;split;[exact Worker|eapply SourcePromiseWorkerPacket.append;[exact Earlier|exact Progress]].
Qed.
End Program.
End SourceParallelReadReadyResult.
Print Assumptions SourceParallelReadReadyResult.exact.
