(** Split installAndPublish at the record store: the actual claimant has
    computed the rich packet and resolved its promise, while the record
    remains taken. The wait handshake supplies the subsequent swap. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceInstallRecordCalls SourceInstallRecordState SourceDiagnosticInstallPacket
 SourceDiagnosticInstallPublication SourceDiagnosticPromiseView SourcePromiseProtocol SourceWorkerSlotPrefix
 SourceDiagnosticConstructedInstall.
Unset Implicit Arguments.
Module SourceDiagnosticPreparedPublication.
Module I:=SourceDiagnosticInstallPublication.
Module R:=SourceInstallRecordCalls.
Module S:=SourceInstallRecordState.
Module P:=SourceDiagnosticInstallPacket.
Module V:=SourceDiagnosticPromiseView.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat).
Definition prepare states ref owner k:=match R.take P.Packet owner ref with
 |Some(taken,true)=>match V.publish mode fuel pins ds hash parts states owner k with
   |Some next=>Some(next,taken,I.packet mode fuel pins ds hash parts states next k)|None=>None end
 |_=>None end.
Theorem from_install states ref owner k next stored q:
 I.install mode fuel pins ds hash parts states ref owner k=Some(next,stored,q)->exists taken,
 prepare states ref owner k=Some(next,taken,q) /\
 R.take P.Packet owner ref=Some(taken,true) /\ R.store P.Packet owner q taken=Some stored.
Proof.
 unfold I.install,prepare;destruct(R.take P.Packet owner ref)as[[taken claim]|]eqn:Claim;[destruct claim|];try discriminate.
 destruct(V.publish mode fuel pins ds hash parts states owner k)as[published|]eqn:Publish;[|discriminate].
 destruct(R.store P.Packet owner(I.packet mode fuel pins ds hash parts states published k)taken)as[out|]eqn:Store;[|discriminate].
 intro Run;inversion Run;subst;exists taken;split;[reflexivity|split;[reflexivity|exact Store]].
Qed.
Theorem complete states ref owner k:0<parts->k<length ds->
 nth_error states k=Some(SourcePromiseProtocol.initial V.Slot)->
 SourceWorkerSlotPrefix.EqualBefore k(V.snapshot states)(SourceDiagnosticConstructedInstall.slots mode fuel pins ds hash parts)->
 R.Ready P.Packet(S.Free P.Packet)ref->exists next taken,
 prepare states ref owner k=Some(next,taken,I.expected mode fuel pins ds hash parts k) /\
 R.Ready P.Packet(S.Taken P.Packet)taken /\
 SourceWorkerSlotPrefix.EqualBefore(S k)(V.snapshot next)(SourceDiagnosticConstructedInstall.slots mode fuel pins ds hash parts).
Proof.
 intros Parts Inside Initial Before Free.
 destruct(I.complete mode fuel pins ds hash parts states ref owner k Parts Inside Initial Before Free)
 as[next[stored[Installed[Stored[After Rest]]]]].
 destruct(from_install states ref owner k next stored(I.expected mode fuel pins ds hash parts k)Installed)
 as[taken[Prepared[Claim Store]]].
 destruct(R.take_complete P.Packet owner(S.Free P.Packet)ref Free)as[actual[Taken Valid]].
 cbn[S.take fst snd]in Taken,Valid;rewrite Claim in Taken;injection Taken as Equal;subst actual.
 exists next,taken;split;[exact Prepared|split;[exact Valid|exact After]].
Qed.
End Program.
End SourceDiagnosticPreparedPublication.
Print Assumptions SourceDiagnosticPreparedPublication.complete.
