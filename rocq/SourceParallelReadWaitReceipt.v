(** A completed literal waitDone reads its packet from the actual record.
    That packet remains justified after locked scheduler-read prefixes. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelRuntimeControlledWait SourceParallelRuntimeControlledWaitReceipt
 SourceParallelCallerMachine SourceParallelRuntimeReadMachine SourceParallelReadTrace SourceParallelReadReceipt
 SourceParallelRuntimeReceiptTransport SourceParallelCallerHistory SourcePromiseFineHistory.
Unset Implicit Arguments.
Module SourceParallelReadWaitReceipt.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Theorem exact stride programs prefix before visits after packet:
 0<parts->SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 SourceParallelRuntimeControlledWait.Runs T mode fuel pins ds hash parts base gate jobs owner key(SourceParallelRuntimeControlledWait.state T before SourceParallelRuntimeControlledWait.Start)visits(SourceParallelRuntimeControlledWait.state T after(SourceParallelRuntimeControlledWait.Done(Some packet)))->
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts(SourceParallelCallerHistory.promises T after)key.
Proof.
 intros Parts Prefix Run;destruct(SourceParallelRuntimeControlledWaitReceipt.received T mode fuel pins ds hash parts base gate jobs owner key before visits after packet Run)as[tail[Tail Receipt]].
 pose proof(SourceParallelRuntimeReadMachine.included T mode fuel pins ds hash parts base gate jobs _ _ _ Tail)as ReadTail.
 destruct(SourceParallelReadTrace.append T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ ReadTail)
 as(joined & Actual & Early & Late).
 eapply SourceParallelReadReceipt.exact;[exact Parts|exact Actual|].
 eapply SourceParallelRuntimeReceiptTransport.weaken;[exact Receipt|exact Late].
Qed.
End Program.
End SourceParallelReadWaitReceipt.
Print Assumptions SourceParallelReadWaitReceipt.exact.
