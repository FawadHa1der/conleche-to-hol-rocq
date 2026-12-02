(** Returned packets from literal retained-head installation. Provenance
    uses the computed body and real stored record in the common runtime;
    final promise meaning follows from that same initialized execution. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelCallerReceipt SourceParallelCallerHistory SourceParallelRuntimeProjection
 SourceParallelRuntimeReceiptTransport SourceParallelRuntimeAppend SourcePromiseInstallerRetained
 SourceParallelInstallBody SourcePromiseFineHistory SourceInstallPublicationControl SourceInstallRecordState SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourceParallelRetainedReceipt.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Inductive Returned(visits:list(SourceParallelCallerMachine.State T))key packet:Prop:=
 |previous:SourceParallelCallerReceipt.Returned T mode fuel pins ds hash parts base gate jobs visits key packet->Returned visits key packet
 |installed:forall claimed endpoint owner cell,
 In claimed visits->In endpoint visits->
 SourcePromiseInstallerRetained.Executed mode fuel pins ds hash parts base gate jobs owner key(SourceParallelCallerMachine.caller T claimed)(SourceParallelCallerMachine.caller T endpoint)->
 nth_error(SourceParallelCallerHistory.records T endpoint)key=Some cell->SourceTypedRefProtocol.cell(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)=Some(SourceInstallRecordState.Done SourceParallelInstallBody.Packet packet)->Returned visits key packet.
Theorem weaken visits larger key packet:Returned visits key packet->(forall state,In state visits->In state larger)->Returned larger key packet.
Proof.
 intros Receipt Included;destruct Receipt as[Earlier|claimed endpoint owner cell Claimed Member Body At Stored].
 - apply previous;eapply SourceParallelRuntimeReceiptTransport.weaken;[exact Earlier|exact Included].
 - eapply installed;[apply Included;exact Claimed|apply Included;exact Member|exact Body|exact At|exact Stored].
Qed.
Theorem exact stride programs visits after key packet:
 0<parts->SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)visits after->
 Returned visits key packet->packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts(SourceParallelCallerHistory.promises T after)key.
Proof.
 intros Parts Run Receipt;destruct Receipt as[Earlier|claimed endpoint owner cell Claimed Member Body At Stored].
 - exact(SourceParallelRuntimeProjection.received T mode fuel pins ds hash parts base gate jobs stride programs visits after key packet Parts Run Earlier).
 - set(anchor:=SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs).
   destruct(SourceParallelRuntimeProjection.history T mode fuel pins ds hash parts base gate jobs anchor _ _ _ Run)as(projected & Actual & Members).
   change(SourceParallelCallerMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.scheduled T anchor(SourceParallelCallerMachine.caller T anchor))projected(SourceParallelRuntimeProjection.retained T anchor after))in Actual.
   rewrite SourceParallelCallerMachine.same in Actual.
   exact(SourceParallelCallerHistory.stored T mode fuel pins ds hash parts base gate jobs stride programs projected(SourceParallelRuntimeProjection.retained T anchor after)(SourceParallelRuntimeProjection.retained T anchor endpoint)key cell packet Parts Actual(Members endpoint Member)At Stored).
Qed.
Theorem append before first mid second after key packet:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before first mid->SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs mid second after->
 Returned first key packet \/ Returned second key packet->exists joined,SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before joined after /\ Returned joined key packet.
Proof.
 intros First Second Receipt;destruct(SourceParallelRuntimeAppend.append T mode fuel pins ds hash parts base gate jobs _ _ _ First _ _ Second)as(joined & Run & Prefix & Suffix).
 exists joined;split;[exact Run|destruct Receipt as[Early|Late];eapply weaken;[exact Early|exact Prefix|exact Late|exact Suffix]].
Qed.
End Program.
End SourceParallelRetainedReceipt.
Print Assumptions SourceParallelRetainedReceipt.exact.
