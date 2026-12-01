(** Worker residual control exposes each promise invocation and tick.
    A resolver returns only after its actual thread phase is Done. Other
    worker steps may interleave through the shared promise array. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseWorkerProgram SourcePromiseQueryProgram SourcePromiseSlotProgram
 SourcePromiseCommitQueries SourcePromiseProtocol SourcePromiseArrayHistory SourceDeferredPromiseLookup
 SourceDiagnosticWorkerResult SourceDiagnosticInstallPacket SourcePredictionLookup SourcePublishedCommit SourceSkelCounters ExportRoundsSet.
Unset Implicit Arguments.
Module SourcePromiseFinePhase.
Module P:=SourcePromiseProtocol.
Module Q:=SourcePromiseQueryProgram.
Module B:=SourcePromiseSlotProgram.
Module H:=SourcePromiseArrayHistory.
Definition Result:=SourcePromiseWorkerProgram.Result.
Definition Packet:=SourceDiagnosticInstallPacket.Packet.
Inductive Phase:=Idle|Checking(key:nat)(remaining:Q.Program Result)|Resolve(key:nat)(result:Result)
 |Active(key:nat)(result:Result)|GoodB(key:nat)(result:Result)(remaining:B.Program bool)|Ready(key:nat)(packet:Packet).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat).
Definition base:=SourcePredictionLookup.actual ds hash parts.
Definition below key:=SourceSkelCounters.predictedEnd(firstn key ds)0.
Definition goodB key result:=SourcePromiseCommitQueries.goodB ds hash base(SourcePublishedCommit.counters ds hash parts)key result.
Inductive Step(owner:nat):list(P.State SourceDeferredPromiseLookup.Slot)->Phase->
 list(P.State SourceDeferredPromiseLookup.Slot)->Phase->Prop:=
 |start:forall states key d,nth_error ds key=Some d->
 Step owner states Idle states(Checking key(SourcePromiseWorkerProgram.program mode fuel pins d))
 |constant:forall states key name continuation answer,SourceDeferredPromiseLookup.constant hash base states(below key)name=Some answer->
 Step owner states(Checking key(Q.constant Result name continuation))states(Checking key(continuation answer))
 |table:forall states key name continuation answer,SourceDeferredPromiseLookup.table hash base states(below key)name=Some answer->
 Step owner states(Checking key(Q.table Result name continuation))states(Checking key(continuation answer))
 |checked:forall states key result,Step owner states(Checking key(Q.ret Result result))states(Resolve key result)
 |missing:forall states key result,nth_error states key=None->Step owner states(Resolve key result)states(GoodB key result(goodB key result))
 |invoke:forall states key result before after,nth_error states key=Some before->
 P.invoke SourceDeferredPromiseLookup.Slot owner(Some(SourceDiagnosticWorkerResult.slotOfRes result))before=Some after->
 Step owner states(Resolve key result)(ExportRoundsSet.set(P.State SourceDeferredPromiseLookup.Slot)states key after)(Active key result)
 |tick:forall states key result before after event,nth_error states key=Some before->
 P.tick SourceDeferredPromiseLookup.Slot owner before=Some(after,event)->
 Step owner states(Active key result)(ExportRoundsSet.set(P.State SourceDeferredPromiseLookup.Slot)states key after)(Active key result)
 |resolved:forall states key result cell,nth_error states key=Some cell->P.threads SourceDeferredPromiseLookup.Slot cell owner=P.Done SourceDeferredPromiseLookup.Slot->
 Step owner states(Active key result)states(GoodB key result(goodB key result))
 |slot:forall states key result index continuation answer,SourceDeferredPromiseLookup.slot states index=Some answer->
 Step owner states(GoodB key result(B.read bool index continuation))states(GoodB key result(continuation answer))
 |packet:forall states key result good,
 Step owner states(GoodB key result(B.ret bool good))states(Ready key(SourceDiagnosticInstallPacket.make key result good)).
Theorem history owner states before out after:Step owner states before out after->H.Runs SourceDeferredPromiseLookup.Slot states out.
Proof.
 intro Actual;destruct Actual;try constructor.
 - eapply H.more;[eapply H.indexed;[exact H|eapply P.call;[exact H0|constructor]]|constructor].
 - eapply H.more;[eapply H.indexed;[exact H|eapply P.step;[exact H0|constructor]]|constructor].
Qed.
End Program.
End SourcePromiseFinePhase.
