(** The first-peek acquisition branch derives packet meaning from its
    actual read and the extended initialized runtime history. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelRuntimeControlledAcquire SourceParallelRuntimeControlledAcquireReceipt
 SourceParallelCallerMachine SourceParallelRuntimeReadMachine SourceParallelReadTrace SourceParallelReadReceipt
 SourceParallelRuntimeReceiptTransport SourceParallelCallerHistory SourcePromiseFineHistory SourcePromiseAcquirePrelude.
Unset Implicit Arguments.
Module SourceParallelReadAcquireReceipt.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Theorem exact stride programs prefix before after packet:
 0<parts->SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 SourceParallelRuntimeControlledAcquire.Call T mode fuel pins ds hash parts base gate jobs owner key before after(SourcePromiseAcquirePrelude.Available packet)->
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts(SourceParallelCallerHistory.promises T after)key.
Proof.
 intros Parts Prefix Call;destruct(SourceParallelRuntimeControlledAcquireReceipt.received T mode fuel pins ds hash parts base gate jobs owner key before after packet Call)as[tail[Tail Receipt]].
 pose proof(SourceParallelRuntimeReadMachine.included T mode fuel pins ds hash parts base gate jobs _ _ _ Tail)as ReadTail.
 destruct(SourceParallelReadTrace.append T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ ReadTail)
 as(joined & Actual & Early & Late).
 eapply SourceParallelReadReceipt.exact;[exact Parts|exact Actual|].
 eapply SourceParallelRuntimeReceiptTransport.weaken;[exact Receipt|exact Late].
Qed.
End Program.
End SourceParallelReadAcquireReceipt.
Print Assumptions SourceParallelReadAcquireReceipt.exact.
