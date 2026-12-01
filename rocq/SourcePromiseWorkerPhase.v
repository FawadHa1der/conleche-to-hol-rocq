(** Executable residual phases of the source worker. Query steps use
    only actual returned lookups. Own publication executes the saved
    resolver protocol; record publication is a separate global step. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseWorkerProgram SourcePromiseQueryProgram
 SourcePromiseSlotProgram SourcePromiseCommitQueries SourcePromiseSlots SourceDeferredPromiseLookup
 SourceDiagnosticWorkerResult SourceDiagnosticInstallPacket SourcePredictionLookup
 SourcePublishedCommit SourceSkelCounters SourcePromiseProtocol SourcePromiseArrayHistory.
Unset Implicit Arguments.
Module SourcePromiseWorkerPhase.
Module Q:=SourcePromiseQueryProgram.
Module B:=SourcePromiseSlotProgram.
Definition Result:=SourcePromiseWorkerProgram.Result.
Definition Packet:=SourceDiagnosticInstallPacket.Packet.
Inductive Phase:=Idle|Checking(key:nat)(remaining:Q.Program Result)|Resolving(key:nat)(result:Result)
 |GoodB(key:nat)(result:Result)(remaining:B.Program bool)|Ready(key:nat)(packet:Packet).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat).
Definition base:=SourcePredictionLookup.actual ds hash parts.
Definition below key:=SourceSkelCounters.predictedEnd(firstn key ds)0.
Definition goodB key result:=SourcePromiseCommitQueries.goodB ds hash base
 (SourcePublishedCommit.counters ds hash parts)key result.
Inductive Step(owner:nat):list(SourcePromiseProtocol.State SourceDeferredPromiseLookup.Slot)->Phase->
 list(SourcePromiseProtocol.State SourceDeferredPromiseLookup.Slot)->Phase->Prop:=
 |start:forall states key d,nth_error ds key=Some d->
   Step owner states Idle states(Checking key(SourcePromiseWorkerProgram.program mode fuel pins d))
 |constant:forall states key name continuation answer,
   SourceDeferredPromiseLookup.constant hash base states(below key)name=Some answer->
   Step owner states(Checking key(Q.constant Result name continuation))states(Checking key(continuation answer))
 |table:forall states key name continuation answer,
   SourceDeferredPromiseLookup.table hash base states(below key)name=Some answer->
   Step owner states(Checking key(Q.table Result name continuation))states(Checking key(continuation answer))
 |checked:forall states key result,Step owner states(Checking key(Q.ret Result result))states(Resolving key result)
 |resolve:forall states key result out,
   SourcePromiseSlots.publish SourceDeferredPromiseLookup.Slot owner key
    (SourceDiagnosticWorkerResult.slotOfRes result)states=Some out->
   Step owner states(Resolving key result)out(GoodB key result(goodB key result))
 |slot:forall states key result index continuation answer,
   SourceDeferredPromiseLookup.slot states index=Some answer->
   Step owner states(GoodB key result(B.read bool index continuation))states(GoodB key result(continuation answer))
 |packet:forall states key result good,
   Step owner states(GoodB key result(B.ret bool good))states(Ready key(SourceDiagnosticInstallPacket.make key result good)).
Theorem history owner states before out after:Step owner states before out after->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot states out.
Proof. intro Run;destruct Run;try constructor;eapply SourcePromiseArrayHistory.publish;exact H. Qed.
End Program.
End SourcePromiseWorkerPhase.
