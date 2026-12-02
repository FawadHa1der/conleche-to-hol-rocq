(** Common execution packet provenance. Read receipts come from the actual
    returned record call; installation receipts retain the executed claimed
    body and its stored result. Endpoint membership ties each receipt to the
    initialized common trace. Enclosing commit control must supply the receipts. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelCallerHistory
 SourcePromiseCallerScheduler SourcePromiseRecordCall SourcePromiseFineSchedulerExecution SourceParallelInstallBody
 SourcePromiseFineHistory SourceInstallPublicationControl SourceInstallRecordState SourceTypedRefProtocol
 SourcePromiseInstallerComputed SourceDiagnosticInstallPacket.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelCallerReceipt.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Inductive Returned(visits:list(SourceParallelCallerMachine.State T))key packet:Prop:=
 |read:forall before endpoint owner,
 In before visits->In endpoint visits->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller T before)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Peek))
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller T endpoint)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Peeked(Some packet))))->Returned visits key packet
 |installed:forall claimed endpoint owner cell,
 In claimed visits->In endpoint visits->
 SourcePromiseInstallerComputed.Executed mode fuel pins ds hash parts base gate jobs owner key(SourceParallelCallerMachine.caller T claimed)(SourceParallelCallerMachine.caller T endpoint)->
 nth_error(SourceParallelCallerHistory.records T endpoint)key=Some cell->SourceTypedRefProtocol.cell(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)=Some(SourceInstallRecordState.Done SourceParallelInstallBody.Packet packet)->
 Returned visits key packet.
Theorem exact stride programs visits after key packet:
 0<parts->SourceParallelCallerMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)visits after->
 Returned visits key packet->packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts(SourceParallelCallerHistory.promises T after)key.
Proof.
 intros Parts Run Receipt;destruct Receipt as[before endpoint owner Before Member Read|claimed endpoint owner cell Claimed Member Body At Stored].
 - destruct(SourcePromiseRecordCall.peek_reply mode fuel pins ds hash parts base gate jobs owner key(SourceParallelCallerMachine.caller T before)(SourceParallelCallerMachine.caller T endpoint)packet Read)as[cell[At Reply]].
   eapply SourceParallelCallerHistory.replied;[exact Parts|exact Run|exact Member|exact At|exact Reply].
 - eapply SourceParallelCallerHistory.stored;[exact Parts|exact Run|exact Member|exact At|exact Stored].
Qed.
Definition Delivered visits(packets:list(option SourceParallelInstallBody.Packet)):=forall key,key<length ds->
 exists packet,nth_error packets key=Some(Some packet) /\ Returned visits key packet.
Theorem packets_exact stride programs visits after packets:
 0<parts->SourceParallelCallerMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)visits after->
 Delivered visits packets->forall key,key<length ds->
 nth_error packets key=Some(Some(SourcePromiseFineHistory.expected mode fuel pins ds hash parts(SourceParallelCallerHistory.promises T after)key)).
Proof.
 intros Parts Run Delivery key Inside;destruct(Delivery key Inside)as[packet[At Receipt]].
 rewrite(exact stride programs visits after key packet Parts Run Receipt)in At;exact At.
Qed.
End Program.
End SourceParallelCallerReceipt.
