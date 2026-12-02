(** Actual read/installation receipts keep their packet meaning at a later
    endpoint. Both receipt membership and initialized execution are derived
    by composing the actual call with its prefix and suffix. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeReadMachine
 SourceParallelReadTrace SourceParallelReadReceipt SourceParallelRuntimeReceiptTransport
 SourceParallelCallerReceipt SourceParallelReadPacketHistory SourcePromiseFineHistory.
Unset Implicit Arguments.
Module SourceParallelReadLaterReceipt.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem exact stride programs prefix before visits after suffix final key packet:
 0<parts->
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after->
 SourceParallelCallerReceipt.Returned T mode fuel pins ds hash parts base gate jobs visits key packet->
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs after suffix final->
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts(SourceParallelReadPacketHistory.promises T final)key.
Proof.
 intros Parts Prefix Call Receipt Later.
 destruct(SourceParallelReadTrace.append T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ Call)as(joined & Initialized & Early & Middle).
 destruct(SourceParallelReadTrace.append T mode fuel pins ds hash parts base gate jobs _ _ _ Initialized _ _ Later)as[whole[Actual[Included Last]]].
 eapply SourceParallelReadReceipt.exact;[exact Parts|exact Actual|].
 eapply SourceParallelRuntimeReceiptTransport.weaken;[exact Receipt|].
 intros state Member;apply Included;apply Middle;exact Member.
Qed.
End Program.
End SourceParallelReadLaterReceipt.
Print Assumptions SourceParallelReadLaterReceipt.exact.
