(** Project the complete concrete installer body to its actual shared
    scheduler execution and literal returned continuation. The projection
    includes publication, dependent collection and the queue tail. *)
From ConLeche Require Import Syntax SourceParallelInstallBody SourceDiagnosticSharedPublication
 SourceDiagnosticSharedInstallNoMark SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorState SourceDeferredCallerProgram.
Unset Implicit Arguments.
Module SourceParallelBodyExecution.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem actual who key s out packet continuation:
 SourceParallelInstallBody.Body mode fuel pins ds hash parts base gate jobs who key s out packet continuation->
 SourceSchedulerQueueActorAmbientExecution.Runs SourceParallelInstallBody.Packet hash base gate ds jobs(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler out) /\
 SourceSchedulerQueueActorState.actors SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler out)who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return continuation).
Proof.
 intro Run;unfold SourceParallelInstallBody.Body in Run.
 destruct Run as[published deps replies collected Published Signal Collect Receipts Keys Buffer Queue Actor PacketEq ContinuationEq].
 destruct Published as[Promise Executed Stored Dependencies Frame].
 split.
 - eapply SourceSchedulerQueueActorAmbientExecution.append;[exact Executed|].
   eapply SourceSchedulerQueueActorAmbientExecution.append;[apply SourceSchedulerQueueActorAmbientExecution.lift;exact Collect|exact Queue].
 - rewrite ContinuationEq;exact Actor.
Qed.
End Program.
End SourceParallelBodyExecution.
Print Assumptions SourceParallelBodyExecution.actual.
