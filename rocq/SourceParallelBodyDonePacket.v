(** The packet returned by an actual installer body remains present in
    its shared record after all dependent releases and queue work. *)
From ConLeche Require Import Syntax SourceParallelInstallBody SourceDiagnosticSharedInstallNoMark
 SourceDiagnosticSharedPublication SourceSchedulerDonePackets SourceInstallDoneArray
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorRecordReady.
Unset Implicit Arguments.
Module SourceParallelBodyDonePacket.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem actual who key s out packet continuation:
 SourceParallelInstallBody.Body mode fuel pins ds hash parts base gate jobs who key s out packet continuation->
 SourceSchedulerQueueActorAmbientExecution.Valid SourceParallelInstallBody.Packet hash base gate ds jobs(SourceParallelInstallBody.scheduler s)->
 SourceSchedulerDonePackets.Holds SourceParallelInstallBody.Packet key packet(SourceParallelInstallBody.scheduler out).
Proof.
 intros Run Valid;unfold SourceParallelInstallBody.Body in Run.
 destruct Run as[published deps replies collected Published Signal Collect Receipts Keys Buffer Queue Actor PacketEq ContinuationEq].
 destruct Published as[Promise Executed Stored Dependencies Frame].
 pose proof(SourceSchedulerQueueActorAmbientExecution.history SourceParallelInstallBody.Packet hash base gate ds jobs _ _ Executed Valid)as PublishedValid.
 assert(PublishedPacket:SourceSchedulerDonePackets.Holds SourceParallelInstallBody.Packet key packet published).
 { rewrite PacketEq;destruct Stored as(cell & At & Cell & Spent).
   eapply SourceInstallDoneArray.stored;[exact At| |exact Cell|exact Spent].
   eapply SourceSchedulerQueueActorRecordReady.valid_at;[exact(proj1 PublishedValid)|exact At]. }
 eapply SourceSchedulerDonePackets.history;[|exact PublishedValid|exact PublishedPacket].
 eapply SourceSchedulerQueueActorAmbientExecution.append;[apply SourceSchedulerQueueActorAmbientExecution.lift;exact Collect|exact Queue].
Qed.
End Program.
End SourceParallelBodyDonePacket.
Print Assumptions SourceParallelBodyDonePacket.actual.
