(** Each live worker carries the prefix it actually executed. Other
    workers' promise operations advance that prefix without supplying
    a checker-result equality or an expected publication value. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseWorkerPhase SourcePromiseQueryPrefix SourcePromiseSlotPrefix
 SourcePromiseQueryProgram SourcePromiseSlotProgram SourcePromiseWorkerProgram SourcePromiseWorkerExecution
 SourcePromiseWorkerHistory SourcePromiseWorkerPacket SourcePromiseArrayHistory SourcePromiseSlots
 SourcePromiseProtocol SourceDeferredPromiseLookup SourceDeferredPromiseTrace SourceDiagnosticWorkerResult.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseWorkerPhaseInvariant.
Module W:=SourcePromiseWorkerPhase.
Module Q:=SourcePromiseQueryProgram.
Module B:=SourcePromiseSlotProgram.
Module QP:=SourcePromiseQueryPrefix.
Module BP:=SourcePromiseSlotPrefix.
Module H:=SourcePromiseArrayHistory.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat).
Definition Checking states key residual:=exists d start events,
 nth_error ds key=Some d /\ H.Good SourceDeferredPromiseLookup.Slot start /\
 QP.Prefix hash(W.base ds hash parts)(W.below ds key)W.Result
 (SourcePromiseWorkerProgram.program mode fuel pins d)start events residual states.
Definition GoodB states owner key result residual:=exists computed published,
 Checking computed key(Q.ret W.Result result) /\
 SourcePromiseSlots.publish SourceDeferredPromiseLookup.Slot owner key
 (SourceDiagnosticWorkerResult.slotOfRes result)computed=Some published /\
 BP.Prefix bool(W.goodB ds hash parts key result)published residual states.
Definition Valid states owner phase:=match phase with
 |W.Idle=>True
 |W.Checking key residual=>Checking states key residual
 |W.Resolving key result=>Checking states key(Q.ret W.Result result)
 |W.GoodB key result residual=>GoodB states owner key result residual
 |W.Ready key packet=>SourcePromiseWorkerHistory.Execution mode fuel pins ds hash parts states owner key packet end.
Theorem checking_later states key residual out:Checking states key residual->
 H.Runs SourceDeferredPromiseLookup.Slot states out->Checking out key residual.
Proof.
 intros(d & start & events & At & Good & Prefix) Later;exists d,start,events.
 split;[exact At|split;[exact Good|eapply QP.later;[exact Prefix|exact Later]]].
Qed.
Theorem later states owner phase out:Valid states owner phase->
 H.Runs SourceDeferredPromiseLookup.Slot states out->Valid out owner phase.
Proof.
 destruct phase;cbn[Valid];intros Before Later.
 - exact I.
 - eapply checking_later;eassumption.
 - eapply checking_later;eassumption.
 - destruct Before as(computed & published & Checked & Published & Prefix).
   exists computed,published;split;[exact Checked|split;[exact Published|eapply BP.later;eassumption]].
 - destruct Before as(start & checked & Executed & Progress);exists start,checked.
   split;[exact Executed|eapply SourcePromiseWorkerPacket.append;eassumption].
Qed.
Theorem step owner states before out after:
 W.Step mode fuel pins ds hash parts owner states before out after->
 H.Good SourceDeferredPromiseLookup.Slot states->Valid states owner before->Valid out owner after.
Proof.
 intro Run;destruct Run as[states key d At|states key name continuation answer Read|
 states key name continuation answer Read|states key result|states key result out Published|
 states key result index continuation answer Read|states key result good];intros Good Before;cbn[Valid]in *.
 - exists d,states,[];split;[exact At|split;[exact Good|constructor]].
 - destruct Before as(d & start & events & At & StartGood & Prefix).
   exists d,start,(events++[SourceDeferredPromiseTrace.Constant(W.below ds key)name answer]).
   split;[exact At|split;[exact StartGood|]].
   eapply QP.append;[exact Prefix|eapply QP.constant;[exact Read|constructor]].
 - destruct Before as(d & start & events & At & StartGood & Prefix).
   exists d,start,(events++[SourceDeferredPromiseTrace.Table(W.below ds key)name answer]).
   split;[exact At|split;[exact StartGood|]].
   eapply QP.append;[exact Prefix|eapply QP.table;[exact Read|constructor]].
 - exact Before.
 - exists states,out;split;[exact Before|split;[exact Published|constructor]].
 - destruct Before as(computed & published & Checked & Published & Prefix).
   exists computed,published;split;[exact Checked|split;[exact Published|]].
   eapply BP.append;[exact Prefix|eapply BP.read;[exact Read|constructor]].
 - destruct Before as(computed & published & Checked & Published & Prefix).
   destruct Checked as(d & start & events & At & StartGood & Worker).
   exists start,states;split;[|constructor].
   eapply SourcePromiseWorkerExecution.run with(d:=d)(events:=events)(result:=result)
    (computed:=computed)(published:=published)(good:=good).
   + exact At.
   + exact StartGood.
   + eapply QP.finished;exact Worker.
   + exact Published.
   + eapply BP.finished;exact Prefix.
   + reflexivity.
Qed.
End Program.
End SourcePromiseWorkerPhaseInvariant.
