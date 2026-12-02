(** An actual completed worker resolves its own promise before publishing
    the record packet. Array length comes from the common initialized runtime;
    it rules out the resolver's genuine missing-index branch. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourcePromiseConcurrentWorker SourcePromiseResolverStored
 SourcePromiseWorkerProgram SourcePromiseWorkerPacket SourcePromiseQueryProgram SourcePromiseSlotProgram
 SourcePromiseCommitQueries SourcePromiseArrayHistory SourcePromiseResolverArray SourceDeferredPromiseLookup
 SourceDeferredPromiseTrace SourceDiagnosticWorkerResult SourceDiagnosticInstallPacket SourcePredictionLookup
 SourcePublishedCommit SourceSkelCounters SourcePromiseProtocol SourcePromiseSlots.
Unset Implicit Arguments.
Module SourcePromiseConcurrentWorkerAvailable.
Module H:=SourcePromiseArrayHistory.
Module D:=SourceDeferredPromiseLookup.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat).
Theorem own states owner key checked packet final:
 SourcePromiseConcurrentWorker.Run mode fuel pins ds hash parts states owner key checked packet->
 H.Runs D.Slot checked final->length final=length ds->
 exists answer,D.slot final key=Some answer.
Proof.
 intros Actual Later Size;destruct Actual as[d events result computed published good At Good Worker Published Checked Packet].
 pose proof(SourcePromiseQueryProgram.trace hash(SourcePredictionLookup.actual ds hash parts)
 (SourceSkelCounters.predictedEnd(firstn key ds)0)SourcePromiseWorkerProgram.Result
 (SourcePromiseWorkerProgram.program mode fuel pins d)states events result computed Worker)as Reads.
 pose proof(proj1(H.history D.Slot states computed
 (SourceDeferredPromiseTrace.progress hash _ states events computed Reads)Good))as ComputedGood.
 pose proof(SourcePromiseResolverArray.interleaved_history D.Slot owner key _ computed published Published)as PublishRun.
 pose proof(proj1(H.history D.Slot computed published PublishRun ComputedGood))as PublishedGood.
 pose proof(SourcePromiseSlotProgram.history bool _ published good checked Checked)as CheckedRun.
 assert(Rest:H.Runs D.Slot published final).
 { eapply SourcePromiseWorkerPacket.append;[exact CheckedRun|exact Later]. }
 assert(Future:H.Runs D.Slot computed final).
 { eapply SourcePromiseWorkerPacket.append;[exact PublishRun|exact Rest]. }
 pose proof(proj1(proj2(H.history D.Slot computed final Future ComputedGood)))as SameSize.
 assert(Inside:key<length computed).
 { rewrite<-SameSize,Size;apply nth_error_Some;rewrite At;discriminate. }
 assert(Available:exists value,H.Read D.Slot D.empty published key value).
 { destruct Published as[computed Missing|computed published before after Lookup Stored Call History].
   - apply nth_error_Some in Inside;contradiction.
   - destruct(SourcePromiseResolverStored.completed D.Slot owner _ before after Call)as[value Value].
     destruct value as[value|].
     + exists value,after;split;[exact Stored|unfold SourcePromiseSlots.read;rewrite Value;reflexivity].
     + exists D.empty,after;split;[exact Stored|unfold SourcePromiseSlots.read;rewrite Value;reflexivity]. }
 destruct Available as[value Read].
 destruct(proj2(proj2(H.history D.Slot published final Rest PublishedGood))D.empty key value Read)
 as[cell[Lookup Value]].
 exists(Some value);unfold D.slot;rewrite Lookup,Value;reflexivity.
Qed.
End Program.
End SourcePromiseConcurrentWorkerAvailable.
Print Assumptions SourcePromiseConcurrentWorkerAvailable.own.
