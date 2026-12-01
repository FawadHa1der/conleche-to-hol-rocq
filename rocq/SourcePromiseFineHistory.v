(** Record histories admit publication only after the whole worker,
    interleaved own-promise call and goodB reads have executed. Their exact packet
    is derived in a common later actual promise state. Ordinary reads,
    claims and reference ticks may interleave across all record indices. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseWorkerProgram SourcePromiseWorkerPacket SourcePromiseConcurrentWorker
 SourcePromiseQueryProgram SourcePromiseSlotProgram SourcePromiseCommitQueries SourcePromiseArrayHistory
 SourcePromiseSlots SourceDeferredPromiseLookup SourceDiagnosticPromiseView SourceDiagnosticWorkerResult
 SourceDiagnosticInstallPacket SourcePredictionLookup SourcePublishedCommit SourceSkelCounters
 SourceInstallComputedControl SourceInstallComputedArray SourceInstallPublicationControl SourceInstallPublicationArray
 SourceInstallRecordState SourceTypedRefProtocol ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseFineHistory.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat).
Definition Packet:=SourceDiagnosticInstallPacket.Packet.
Definition expected final key:=SourceDiagnosticInstallPacket.computed mode fuel pins ds hash
 (SourcePredictionLookup.actual ds hash parts)(SourceDiagnosticPromiseView.snapshot final)
 (SourcePublishedCommit.counters ds hash parts)key.
Definition Execution final owner key packet:=exists states checked,
 SourcePromiseConcurrentWorker.Run mode fuel pins ds hash parts states owner key checked packet /\
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot checked final.
Theorem computed final owner key packet:0<parts->Execution final owner key packet->packet=expected final key.
Proof.
 intros Parts(states & checked & Executed & Later).
 exact(SourcePromiseConcurrentWorker.stable mode fuel pins ds hash parts states owner key checked packet final Parts Executed Later).
Qed.
Inductive Call final key:SourceInstallPublicationControl.State Packet->
 SourceTypedRefProtocol.Event(SourceInstallRecordState.RecordState Packet)bool->SourceInstallPublicationControl.State Packet->Prop:=
 |read:forall cell owner out,SourceInstallPublicationControl.get Packet owner cell=Some out->
   Call final key cell SourceTypedRefProtocol.Silent out
 |claim:forall cell owner out,SourceInstallPublicationControl.take Packet owner cell=Some out->
   Call final key cell SourceTypedRefProtocol.Silent out
 |publish:forall cell owner packet out,Execution final owner key packet->
   SourceInstallPublicationControl.publish Packet owner packet cell=Some out->
   Call final key cell SourceTypedRefProtocol.Silent out
 |tick:forall cell owner out event,SourceInstallPublicationControl.advance Packet owner cell=Some(out,event)->
   Call final key cell event out.
Theorem call_computed final key cell event out:0<parts->Call final key cell event out->
 SourceInstallComputedControl.Step Packet(expected final key)cell event out.
Proof.
 intros Parts Run;destruct Run as[cell owner out Read|cell owner out Claim|cell owner packet out Executed Published|cell owner out event Tick].
 - eapply SourceInstallComputedControl.read;exact Read.
 - eapply SourceInstallComputedControl.claim;exact Claim.
 - rewrite(computed final owner key packet Parts Executed)in Published;eapply SourceInstallComputedControl.publish;exact Published.
 - eapply SourceInstallComputedControl.tick;exact Tick.
Qed.
Inductive Step final:list(SourceInstallPublicationControl.State Packet)->SourceInstallPublicationArray.Event Packet->
 list(SourceInstallPublicationControl.State Packet)->Prop:=
 |indexed:forall refs key before event after,nth_error refs key=Some before->Call final key before event after->
 Step final refs(key,event)(ExportRoundsSet.set(SourceInstallPublicationControl.State Packet)refs key after).
Inductive Runs final:list(SourceInstallPublicationControl.State Packet)->list(SourceInstallPublicationArray.Event Packet)->
 list(SourceInstallPublicationControl.State Packet)->Prop:=
 |done:forall refs,Runs final refs[]refs
 |more:forall refs event mid events out,Step final refs event mid->Runs final mid events out->Runs final refs(event::events)out.
Theorem step_computed final refs event out:0<parts->Step final refs event out->
 SourceInstallComputedArray.Step Packet(expected final)refs event out.
Proof.
 intros Parts Run;destruct Run as[refs key before event after At Call].
 eapply SourceInstallComputedArray.indexed;[exact At|eapply call_computed;[exact Parts|exact Call]].
Qed.
Theorem history final refs events out:0<parts->Runs final refs events out->
 SourceInstallComputedArray.Runs Packet(expected final)refs events out.
Proof.
 intros Parts Run;induction Run as[refs|refs event mid events out First Rest IH].
 - apply SourceInstallComputedArray.done.
 - eapply SourceInstallComputedArray.more;[eapply step_computed;[exact Parts|exact First]|exact IH].
Qed.
End Program.
End SourcePromiseFineHistory.
