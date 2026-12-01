(** Residual worker prefixes survive every other worker's actual promise
    steps. The active resolver retains its real invocation and projected
    protocol history; its returned packet is reconstructed from execution. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseFinePhase SourcePromiseQueryPrefix SourcePromiseSlotPrefix
 SourcePromiseQueryProgram SourcePromiseSlotProgram SourcePromiseWorkerProgram SourcePromiseConcurrentWorker
 SourcePromiseWorkerPacket SourcePromiseArrayHistory SourcePromiseArrayProjection SourcePromiseResolverArray
 SourcePromiseProtocol SourceDeferredPromiseLookup SourceDeferredPromiseTrace SourceDiagnosticWorkerResult.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseFineInvariant.
Module W:=SourcePromiseFinePhase.
Module P:=SourcePromiseProtocol.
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
Definition Active states owner key result:=exists computed original invoked current,
 Checking computed key(Q.ret W.Result result) /\ nth_error computed key=Some original /\
 P.invoke SourceDeferredPromiseLookup.Slot owner(Some(SourceDiagnosticWorkerResult.slotOfRes result))original=Some invoked /\
 nth_error states key=Some current /\ P.Runs SourceDeferredPromiseLookup.Slot invoked current /\
 H.Runs SourceDeferredPromiseLookup.Slot computed states.
Definition GoodB states owner key result residual:=exists computed published,
 Checking computed key(Q.ret W.Result result) /\
 SourcePromiseResolverArray.Interleaved SourceDeferredPromiseLookup.Slot owner key(Some(SourceDiagnosticWorkerResult.slotOfRes result))computed published /\
 BP.Prefix bool(W.goodB ds hash parts key result)published residual states.
Definition Execution states owner key packet:=exists start checked,
 SourcePromiseConcurrentWorker.Run mode fuel pins ds hash parts start owner key checked packet /\
 H.Runs SourceDeferredPromiseLookup.Slot checked states.
Definition Valid states owner phase:=match phase with
 |W.Idle=>True|W.Checking key residual=>Checking states key residual
 |W.Resolve key result=>Checking states key(Q.ret W.Result result)
 |W.Active key result=>Active states owner key result
 |W.GoodB key result residual=>GoodB states owner key result residual
 |W.Ready key packet=>Execution states owner key packet end.
Theorem checking_later states key residual out:Checking states key residual->
 H.Runs SourceDeferredPromiseLookup.Slot states out->Checking out key residual.
Proof.
 intros(d & start & events & At & Good & Prefix)Later;exists d,start,events.
 split;[exact At|split;[exact Good|eapply QP.later;[exact Prefix|exact Later]]].
Qed.
Theorem active_later states owner key result out:Active states owner key result->
 H.Runs SourceDeferredPromiseLookup.Slot states out->Active out owner key result.
Proof.
 intros(computed & original & invoked & current & Checked & At & Invoke & Current & Protocol & History)Later.
 destruct(SourcePromiseArrayProjection.history SourceDeferredPromiseLookup.Slot states out Later key current Current)
 as[after[After Trace]].
 exists computed,original,invoked,after;split;[exact Checked|split;[exact At|split;[exact Invoke|split;[exact After|split]]]].
 - eapply SourcePromiseArrayProjection.append;[exact Protocol|exact Trace].
 - eapply SourcePromiseWorkerPacket.append;[exact History|exact Later].
Qed.
Theorem later states owner phase out:Valid states owner phase->
 H.Runs SourceDeferredPromiseLookup.Slot states out->Valid out owner phase.
Proof.
 destruct phase;cbn[Valid];intros Before Later.
 - exact I.
 - eapply checking_later;eassumption.
 - eapply checking_later;eassumption.
 - eapply active_later;eassumption.
 - destruct Before as(computed & published & Checked & Published & Prefix).
   exists computed,published;split;[exact Checked|split;[exact Published|eapply BP.later;eassumption]].
 - destruct Before as(start & checked & Executed & History);exists start,checked.
   split;[exact Executed|eapply SourcePromiseWorkerPacket.append;eassumption].
Qed.
Theorem step owner states before out after:
 W.Step mode fuel pins ds hash parts owner states before out after->
 H.Good SourceDeferredPromiseLookup.Slot states->Valid states owner before->Valid out owner after.
Proof.
 intro Actual;pose proof(W.history mode fuel pins ds hash parts owner states before out after Actual)as Progress.
 destruct Actual as[states key d At|states key name continuation answer Read|states key name continuation answer Read|
 states key result|states key result Missing|states key result original invoked At Invoke|
 states key result original invoked event At Tick|states key result cell At Done|
 states key result index continuation answer Read|states key result good];intros Good Before;cbn[Valid]in *.
 - exists d,states,[];split;[exact At|split;[exact Good|constructor]].
 - destruct Before as(d & start & events & At & StartGood & Prefix).
   exists d,start,(events++[SourceDeferredPromiseTrace.Constant(W.below ds key)name answer]).
   split;[exact At|split;[exact StartGood|eapply QP.append;[exact Prefix|eapply QP.constant;[exact Read|constructor]]]].
 - destruct Before as(d & start & events & At & StartGood & Prefix).
   exists d,start,(events++[SourceDeferredPromiseTrace.Table(W.below ds key)name answer]).
   split;[exact At|split;[exact StartGood|eapply QP.append;[exact Prefix|eapply QP.table;[exact Read|constructor]]]].
 - exact Before.
 - exists states,states;split;[exact Before|split;[apply SourcePromiseResolverArray.absent;exact Missing|constructor]].
 - exists states,original,invoked,invoked;split;[exact Before|split;[exact At|split;[exact Invoke|split]]].
   + eapply H.same;exact At.
   + split;[constructor|exact Progress].
 - eapply active_later;[exact Before|exact Progress].
 - destruct Before as(computed & original & invoked & current & Checked & Original & Invoke & Current & Protocol & History).
   rewrite At in Current;injection Current as Equal;subst current.
   exists computed,states;split;[exact Checked|split;[|constructor]].
   eapply SourcePromiseResolverArray.called;[exact Original|exact At|exists invoked;split;[exact Invoke|split;assumption]|exact History].
 - destruct Before as(computed & published & Checked & Published & Prefix).
   exists computed,published;split;[exact Checked|split;[exact Published|eapply BP.append;[exact Prefix|eapply BP.read;[exact Read|constructor]]]].
 - destruct Before as(computed & published & Checked & Published & Prefix).
   destruct Checked as(d & start & events & At & StartGood & Worker).
   exists start,states;split;[|constructor].
   eapply SourcePromiseConcurrentWorker.run with(d:=d)(events:=events)(result:=result)(computed:=computed)(published:=published)(good:=good).
   + exact At.
   + exact StartGood.
   + eapply QP.finished;exact Worker.
   + exact Published.
   + eapply BP.finished;exact Prefix.
   + reflexivity.
Qed.
End Program.
End SourcePromiseFineInvariant.
