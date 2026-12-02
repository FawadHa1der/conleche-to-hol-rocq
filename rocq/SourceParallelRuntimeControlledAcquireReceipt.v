(** A literal acquisition returning its first peek packet carries an
    actual record-read witness. Initialization derives packet meaning. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelRuntimeControlledAcquire SourceParallelCallerMachine
 SourceParallelRuntimeMachine SourceParallelRuntimeAppend SourceParallelCallerReceipt
 SourceParallelRuntimeReceiptTransport SourceParallelRuntimeProjection SourceParallelCallerHistory
 SourcePromiseFineHistory SourcePromiseAcquirePrelude SourcePromiseRecordCall.
Unset Implicit Arguments.
Module SourceParallelRuntimeControlledAcquireReceipt.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Theorem received before after packet:
 SourceParallelRuntimeControlledAcquire.Call T mode fuel pins ds hash parts base gate jobs owner key before after(SourcePromiseAcquirePrelude.Available packet)->
 exists visits,SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after /\
 SourceParallelCallerReceipt.Returned T mode fuel pins ds hash parts base gate jobs visits key packet.
Proof.
 intro Call.
 destruct(SourceParallelRuntimeControlledAcquire.actual T mode fuel pins ds hash parts base gate jobs owner key before after _ Call)as[visits Run].
 destruct Call as[Control Frame].
 pose proof(SourcePromiseAcquirePrelude.selected mode fuel pins ds hash parts base gate jobs owner key _ _ _ Control)as Read.
 exists visits;split;[exact Run|].
 eapply SourceParallelCallerReceipt.read with(before:=before)(endpoint:=after)(owner:=owner).
 - exact(proj1(SourceParallelRuntimeAppend.endpoints T mode fuel pins ds hash parts base gate jobs _ _ _ Run)).
 - exact(proj2(SourceParallelRuntimeAppend.endpoints T mode fuel pins ds hash parts base gate jobs _ _ _ Run)).
 - exact Read.
Qed.
Theorem exact stride programs prefix before after packet:
 0<parts->SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 SourceParallelRuntimeControlledAcquire.Call T mode fuel pins ds hash parts base gate jobs owner key before after(SourcePromiseAcquirePrelude.Available packet)->
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts(SourceParallelCallerHistory.promises T after)key.
Proof.
 intros Parts Prefix Call;destruct(received before after packet Call)as[tail[Tail Receipt]].
 destruct(SourceParallelRuntimeAppend.append T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ Tail)
 as(joined & Actual & Early & Late).
 eapply SourceParallelRuntimeProjection.received;[exact Parts|exact Actual|].
 eapply SourceParallelRuntimeReceiptTransport.weaken;[exact Receipt|exact Late].
Qed.
End Program.
End SourceParallelRuntimeControlledAcquireReceipt.
Print Assumptions SourceParallelRuntimeControlledAcquireReceipt.received.
Print Assumptions SourceParallelRuntimeControlledAcquireReceipt.exact.
