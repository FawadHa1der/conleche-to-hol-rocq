(** A returned waitDone packet is witnessed by its actual record read
    in this same control execution. The control cannot manufacture a packet
    during sleeping, wakeup, reference updates or accounting. Its witness
    lifts into the common runtime's existing receipt and checker path. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelRuntimeControlledWait SourceParallelCallerMachine
 SourceParallelRuntimeMachine SourceParallelRuntimeAppend SourceParallelCallerReceipt
 SourceParallelRuntimeReceiptTransport SourceParallelRuntimeProjection SourceParallelCallerHistory
 SourcePromiseFineHistory.
Unset Implicit Arguments.
Module SourceParallelRuntimeControlledWaitReceipt.
Section Result.
Context(T:Type).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Definition ReadAt(before after:SourceParallelRuntimeControlledWait.State T)packet:=SourceParallelRuntimeControlledWait.Read T mode fuel pins ds hash parts base gate jobs owner key
 (SourceParallelRuntimeControlledWait.machine T before)(SourceParallelCallerMachine.caller T(SourceParallelRuntimeControlledWait.machine T after))(Some packet).
Definition Origin(visits:list(SourceParallelRuntimeControlledWait.State T))packet:=exists before after,
 In before visits /\ In after visits /\ ReadAt before after packet.
Theorem one before after:SourceParallelRuntimeControlledWait.Step T mode fuel pins ds hash parts base gate jobs owner key before after->forall packet,
 SourceParallelRuntimeControlledWait.carried(SourceParallelRuntimeControlledWait.control T after)=Some packet->SourceParallelRuntimeControlledWait.carried(SourceParallelRuntimeControlledWait.control T before)=Some packet \/ ReadAt before after packet.
Proof.
 intro Run;destruct Run as[s Missing|s cell At|s out answer ReadCall|s time Clock|
 s started events raw old Write|s started raw Request|s started raw Acquire|s started out answer ReadCall|
 s started raw Sleeping|s started raw Acquire|s started packet raw Release|s started packet events raw old Write|
 s started packet time Clock|s started finished packet events raw actual Modify|s out phase Blocked Actual Pending Foreign Cell Thread Mutex];
 cbn[SourceParallelRuntimeControlledWait.control SourceParallelRuntimeControlledWait.carried];intros observed Value;try discriminate.
 - destruct answer as[packet|];cbn[SourceParallelRuntimeControlledWait.carried]in Value;[|discriminate].
   injection Value as Equal;subst observed;right;exact ReadCall.
 - destruct answer as[packet|];cbn[SourceParallelRuntimeControlledWait.carried]in Value;[|discriminate].
   injection Value as Equal;subst observed;right;exact ReadCall.
 - left;exact Value.
 - left;exact Value.
 - left;exact Value.
 - left;exact Value.
 - left;exact Value.
Qed.
Theorem origins before visits after:SourceParallelRuntimeControlledWait.Runs T mode fuel pins ds hash parts base gate jobs owner key before visits after->
 forall larger,(forall s,In s visits->In s larger)->
 (forall packet,SourceParallelRuntimeControlledWait.carried(SourceParallelRuntimeControlledWait.control T before)=Some packet->Origin larger packet)->
 forall packet,SourceParallelRuntimeControlledWait.carried(SourceParallelRuntimeControlledWait.control T after)=Some packet->Origin larger packet.
Proof.
 intro Run;induction Run as[s|s mid visits out First Rest IH];intros larger Members Earlier.
 - exact Earlier.
 - apply IH.
   + intros q Inside;apply Members;right;exact Inside.
   + intros packet Carries;destruct(one s mid First packet Carries)as[Prior|Read].
     * exact(Earlier packet Prior).
     * exists s,mid;split;[apply Members;left;reflexivity|split].
       -- apply Members;right;exact(proj1(SourceParallelRuntimeControlledWait.endpoints T mode fuel pins ds hash parts base gate jobs owner key _ _ _ Rest)).
       -- exact Read.
Qed.
Theorem received before visits after packet:
 SourceParallelRuntimeControlledWait.Runs T mode fuel pins ds hash parts base gate jobs owner key(SourceParallelRuntimeControlledWait.state T before SourceParallelRuntimeControlledWait.Start)visits(SourceParallelRuntimeControlledWait.state T after(SourceParallelRuntimeControlledWait.Done(Some packet)))->
 exists raw,SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before raw after /\
 SourceParallelCallerReceipt.Returned T mode fuel pins ds hash parts base gate jobs raw key packet.
Proof.
 intro Run;assert(Receipt:Origin visits packet).
 { eapply origins;[exact Run|intros s Inside;exact Inside|intros observed Impossible;discriminate|reflexivity]. }
 destruct Receipt as[readBefore[readAfter[Before[After Read]]]].
 destruct(SourceParallelRuntimeControlledWait.actual T mode fuel pins ds hash parts base gate jobs owner key _ _ _ Run)as[raw[Actual Members]].
 exists raw;split;[exact Actual|eapply SourceParallelCallerReceipt.read with(before:=SourceParallelRuntimeControlledWait.machine T readBefore)(endpoint:=SourceParallelRuntimeControlledWait.machine T readAfter)(owner:=owner)].
 - apply Members;exact Before.
 - apply Members;exact After.
 - exact Read.
Qed.
Theorem exact stride programs prefix before visits after packet:
 0<parts->SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 SourceParallelRuntimeControlledWait.Runs T mode fuel pins ds hash parts base gate jobs owner key(SourceParallelRuntimeControlledWait.state T before SourceParallelRuntimeControlledWait.Start)visits(SourceParallelRuntimeControlledWait.state T after(SourceParallelRuntimeControlledWait.Done(Some packet)))->
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts(SourceParallelCallerHistory.promises T after)key.
Proof.
 intros Parts Prefix Run;destruct(received before visits after packet Run)as[tail[Tail Receipt]].
 destruct(SourceParallelRuntimeAppend.append T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ Tail)
 as(joined & Actual & Early & Late).
 eapply SourceParallelRuntimeProjection.received;[exact Parts|exact Actual|].
 eapply SourceParallelRuntimeReceiptTransport.weaken;[exact Receipt|exact Late].
Qed.
End Program.
End Result.
End SourceParallelRuntimeControlledWaitReceipt.
Print Assumptions SourceParallelRuntimeControlledWaitReceipt.received.
Print Assumptions SourceParallelRuntimeControlledWaitReceipt.exact.
