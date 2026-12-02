(** Literal record-read and claim requests share the real typed-reference
    invocation. Their result is still determined by subsequent actual ticks. *)
From ConLeche Require Import SourcePromiseRecordCall SourcePromiseFineRecordAction SourceParallelInstallBody
 SourceInstallPublicationControl SourceInstallRecordState SourceTypedRefProtocol SourceTypedRefHistory.
Unset Implicit Arguments.
Module SourcePromiseRecordCommand.
Definition operation command:SourceTypedRefHistory.Request(SourceInstallRecordState.RecordState SourceParallelInstallBody.Packet)bool:=match command with
 |SourcePromiseRecordCall.Peek=>@SourceTypedRefHistory.Get(SourceInstallRecordState.RecordState SourceParallelInstallBody.Packet)bool|SourcePromiseRecordCall.Take=>SourceTypedRefHistory.ModifyGet(SourceInstallRecordState.take SourceParallelInstallBody.Packet)end.
Definition silent:=@SourceTypedRefProtocol.Silent(SourceInstallRecordState.RecordState SourceParallelInstallBody.Packet)bool.
Theorem invoked command owner cell raw:
 SourceTypedRefHistory.invoke(SourceInstallRecordState.RecordState SourceParallelInstallBody.Packet)bool owner(operation command)(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)=Some raw->
 SourcePromiseFineRecordAction.run(SourcePromiseRecordCall.action command owner)cell=Some(SourceInstallPublicationControl.kept SourceParallelInstallBody.Packet cell raw,silent).
Proof.
 destruct command;intro Invoke;cbn[operation]in Invoke.
 - change(option_map(fun out=>(out,silent))(option_map(SourceInstallPublicationControl.kept SourceParallelInstallBody.Packet cell)(SourceTypedRefHistory.invoke(SourceInstallRecordState.RecordState SourceParallelInstallBody.Packet)bool owner SourceTypedRefHistory.Get(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)))=Some(SourceInstallPublicationControl.kept SourceParallelInstallBody.Packet cell raw,silent)).
   rewrite Invoke;reflexivity.
 - change(option_map(fun out=>(out,silent))(option_map(SourceInstallPublicationControl.kept SourceParallelInstallBody.Packet cell)(SourceTypedRefHistory.invoke(SourceInstallRecordState.RecordState SourceParallelInstallBody.Packet)bool owner(SourceTypedRefHistory.ModifyGet(SourceInstallRecordState.take SourceParallelInstallBody.Packet))(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)))=Some(SourceInstallPublicationControl.kept SourceParallelInstallBody.Packet cell raw,silent)).
   rewrite Invoke;reflexivity.
Qed.
Theorem physical command owner cell raw:
 SourceTypedRefHistory.invoke(SourceInstallRecordState.RecordState SourceParallelInstallBody.Packet)bool owner(operation command)(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)=Some raw->
 SourceInstallPublicationControl.Step SourceParallelInstallBody.Packet cell silent(SourceInstallPublicationControl.kept SourceParallelInstallBody.Packet cell raw).
Proof.
 destruct command;intro Invoke;cbn[operation]in Invoke.
 - eapply SourceInstallPublicationControl.read;unfold SourceInstallPublicationControl.get;rewrite Invoke;reflexivity.
 - eapply SourceInstallPublicationControl.claim;unfold SourceInstallPublicationControl.take;rewrite Invoke;reflexivity.
Qed.
End SourcePromiseRecordCommand.
