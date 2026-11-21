(** The actual claimant computes the worker, resolves its promise and
    then executes the complete record-store/wait handshake. The published
    packet is derived from the final logical worker, not supplied. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceDiagnosticPreparedPublication SourceDiagnosticInstallPublication
 SourceDiagnosticInstallPacket SourceDiagnosticPromiseView SourceDiagnosticConstructedInstall SourceWorkerSlotPrefix
 SourcePromiseProtocol SourceInstallRecordCalls SourceInstallRecordState SourceTypedRefProtocol SourceValueRefCalls
 SourceInstallWaitProtocol SourceInstallWaitRefs SourceInstallWaitDrive.
Unset Implicit Arguments.
Module SourceDiagnosticHandshakePublication.
Module I:=SourceDiagnosticPreparedPublication.
Module V:=SourceDiagnosticPromiseView.
Module P:=SourceDiagnosticInstallPacket.
Module Q:=SourceInstallWaitRefs.
Module H:=SourceInstallWaitProtocol.
Module D:=SourceInstallWaitDrive.
Module R:=SourceInstallRecordCalls.
Module S:=SourceInstallRecordState.
Module T:=SourceTypedRefProtocol.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(commitOwner:nat).
Definition start taken:Q.State P.Packet:=Q.mkState P.Packet H.initial taken(T.initial 0).
Definition run states ref owner k:=match I.prepare mode fuel pins ds hash parts states ref owner k with
 |None=>None|Some(next,taken,q)=>Some(next,D.drive P.Packet q commitOwner owner k 16(start taken),q)end.
Local Opaque D.drive.
Theorem complete states ref owner k:0<parts->k<length ds->
 nth_error states k=Some(SourcePromiseProtocol.initial V.Slot)->
 SourceWorkerSlotPrefix.EqualBefore k(V.snapshot states)(SourceDiagnosticConstructedInstall.slots mode fuel pins ds hash parts)->
 R.Ready P.Packet(S.Free P.Packet)ref->exists next finished,
 run states ref owner k=Some(next,finished,SourceDiagnosticInstallPublication.expected mode fuel pins ds hash parts k) /\
 H.commit(Q.control P.Packet finished)=H.Returned /\ H.installer(Q.control P.Packet finished)=H.Finished /\
 R.Ready P.Packet(S.Done P.Packet(SourceDiagnosticInstallPublication.expected mode fuel pins ds hash parts k))(Q.record P.Packet finished) /\
 SourceValueRefCalls.Ready nat 0(Q.waiting P.Packet finished) /\
 SourceWorkerSlotPrefix.EqualBefore(S k)(V.snapshot next)(SourceDiagnosticConstructedInstall.slots mode fuel pins ds hash parts).
Proof.
 intros Parts Inside Initial Before Free.
 destruct(I.complete mode fuel pins ds hash parts states ref owner k Parts Inside Initial Before Free)
 as[next[taken[Prepared[Taken After]]]].
 set(q:=SourceDiagnosticInstallPublication.expected mode fuel pins ds hash parts k).
 assert(Ready:Q.Ready P.Packet q k(start taken)).
 {split;[exact Taken|apply SourceValueRefCalls.initial_ready]. }
 pose proof(D.complete P.Packet q commitOwner owner k(start taken)Ready eq_refl)
 as[Returned[Finished[Record Waiting]]].
 exists next,(D.drive P.Packet q commitOwner owner k 16(start taken));split.
 - unfold run;rewrite Prepared;reflexivity.
 - split;[exact Returned|split;[exact Finished|split;[exact Record|split;[exact Waiting|exact After]]]].
Qed.
End Program.
End SourceDiagnosticHandshakePublication.
Print Assumptions SourceDiagnosticHandshakePublication.complete.
