(** Retain actual packet receipts when composing runtime call traces.
    Both receipt endpoints stay in the joined trace; no independent
    packet meaning or completed caller history is supplied. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeAppend SourceParallelCallerReceipt.
Unset Implicit Arguments.
Module SourceParallelRuntimeReceiptTransport.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem weaken visits larger key packet:
 SourceParallelCallerReceipt.Returned T mode fuel pins ds hash parts base gate jobs visits key packet->
 (forall state,In state visits->In state larger)->
 SourceParallelCallerReceipt.Returned T mode fuel pins ds hash parts base gate jobs larger key packet.
Proof.
 intro Receipt;destruct Receipt as[before endpoint owner Before Endpoint Read|claimed endpoint owner cell Claimed Endpoint Body At Stored];intro Included.
 - eapply SourceParallelCallerReceipt.read;[apply Included;exact Before|apply Included;exact Endpoint|exact Read].
 - eapply SourceParallelCallerReceipt.installed;[apply Included;exact Claimed|apply Included;exact Endpoint|exact Body|exact At|exact Stored].
Qed.
Theorem append before first mid second after key packet:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before first mid->
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs mid second after->
 SourceParallelCallerReceipt.Returned T mode fuel pins ds hash parts base gate jobs first key packet \/
 SourceParallelCallerReceipt.Returned T mode fuel pins ds hash parts base gate jobs second key packet->
 exists joined,SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before joined after /\
 SourceParallelCallerReceipt.Returned T mode fuel pins ds hash parts base gate jobs joined key packet.
Proof.
 intros First Second Receipt.
 destruct(SourceParallelRuntimeAppend.append T mode fuel pins ds hash parts base gate jobs _ _ _ First _ _ Second)as(joined & Run & Prefix & Suffix).
 exists joined;split;[exact Run|destruct Receipt as[Early|Late];eapply weaken;[exact Early|exact Prefix|exact Late|exact Suffix]].
Qed.
End Program.
End SourceParallelRuntimeReceiptTransport.
Print Assumptions SourceParallelRuntimeReceiptTransport.append.
