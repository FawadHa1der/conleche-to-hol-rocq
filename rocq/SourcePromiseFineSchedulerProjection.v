(** Every actual scheduler/evaluation effect is a real global worker
    step or leaves its complete projection unchanged. The source
    initialization supplies the global initial state exactly. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseFineSchedulerExecution SourcePromiseFineGlobalExecution
 SourcePromiseFineRecordAction SourcePromiseFinePhase SourceParallelInstallBody SourceParallelWorkerInitial
 SourceSchedulerQueueActorPacketOrigin SourceDependencyGraph SourceInstallPublicationArray.
Unset Implicit Arguments.
Module SourcePromiseFineSchedulerProjection.
Module S:=SourcePromiseFineSchedulerExecution.
Module G:=SourcePromiseFineGlobalExecution.
Module B:=SourceParallelInstallBody.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem initial:S.project(S.initial ds hash base gate jobs)=G.initial(length ds).
Proof.
 change(G.state(repeat(SourcePromiseProtocol.SourcePromiseProtocol.initial SourceDeferredPromiseLookup.SourceDeferredPromiseLookup.Slot)(length ds))
 (fun _=>SourcePromiseFinePhase.Idle)
 (SourceInstallPublicationArray.initial B.Packet(length(SourceDependencyGraph.run hash base gate ds jobs)))=G.initial(length ds)).
 rewrite SourceDependencyGraph.size;reflexivity.
Qed.
Theorem one s out:S.Step mode fuel pins ds hash parts base gate jobs s out->
 S.project out=S.project s \/ G.Step mode fuel pins ds hash parts(S.project s)(S.project out).
Proof.
 intro Run;destruct Run as[s owner out phase Worker|s key cell action next event scheduler At Allowed Call Actual Records|
 s scheduler Actual Records|s out event Actual|s out Actual].
 - right;change(G.Step mode fuel pins ds hash parts(S.project s)(G.changed(S.project s)owner phase out)).
   apply G.worker;exact Worker.
 - right;change(G.Step mode fuel pins ds hash parts(S.project s)
    (G.state(B.promises(S.body s))(SourcePromiseFineRecordAction.after(S.workers s)action)
      (SourceSchedulerQueueActorPacketOrigin.records B.Packet scheduler))).
   rewrite Records;eapply SourcePromiseFineRecordAction.global;[exact At|exact Allowed|exact Call].
 - left;change(G.state(B.promises(S.body s))(S.workers s)(SourceSchedulerQueueActorPacketOrigin.records B.Packet scheduler)=S.project s).
   rewrite Records;reflexivity.
 - left;reflexivity.
 - left;reflexivity.
Qed.
End Program.
End SourcePromiseFineSchedulerProjection.
