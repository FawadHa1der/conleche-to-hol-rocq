(** Actual returned record packets retain their exact computed meaning
    across initialized extended-runtime histories, including locked reads. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeReadMachine
 SourceParallelCallerReceipt SourceParallelReadPacketHistory SourcePromiseRecordCall SourcePromiseFineHistory.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelReadReceipt.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem exact stride programs visits after key packet:
 0<parts->SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)visits after->
 SourceParallelCallerReceipt.Returned T mode fuel pins ds hash parts base gate jobs visits key packet->packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts(SourceParallelReadPacketHistory.promises T after)key.
Proof.
 intros Parts Run Receipt;destruct Receipt as[before endpoint owner Before Member Read|claimed endpoint owner cell Claimed Member Body At Stored].
 - destruct(SourcePromiseRecordCall.peek_reply mode fuel pins ds hash parts base gate jobs owner key(SourceParallelCallerMachine.caller T before)(SourceParallelCallerMachine.caller T endpoint)packet Read)as[cell[At Reply]].
   eapply SourceParallelReadPacketHistory.replied;[exact Parts|exact Run|exact Member|exact At|exact Reply].
 - eapply SourceParallelReadPacketHistory.stored;[exact Parts|exact Run|exact Member|exact At|exact Stored].
Qed.
End Program.
End SourceParallelReadReceipt.
Print Assumptions SourceParallelReadReceipt.exact.
