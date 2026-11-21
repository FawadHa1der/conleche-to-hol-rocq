(** Computed value-control path of tryTake followed by installAndPublish:
    claim the reference, compute the rich worker, resolve its own promise,
    check goodB, and swap the exact packet into the record reference.
    Marking, wakeup and dependency release are separate runtime effects. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceTypedRefProtocol SourceInstallRecordState SourceInstallRecordCalls
 SourcePromiseProtocol SourcePromiseSlots SourceDiagnosticPromiseView SourceDiagnosticWorkerPrefix
 SourceDiagnosticGoodPrefix SourceDiagnosticWorkerResult SourceDiagnosticInstallPacket
 SourceDiagnosticConstructedInstall SourceDiagnosticConstructedParallel SourcePredictionLookup SourcePublishedCommit SourceWorkerSlotPrefix.
Unset Implicit Arguments.
Module SourceDiagnosticInstallPublication.
Module V:=SourceDiagnosticPromiseView.
Module R:=SourceInstallRecordCalls.
Module T:=SourceTypedRefProtocol.
Module S:=SourceInstallRecordState.
Module P:=SourceDiagnosticInstallPacket.
Module C:=SourceDiagnosticConstructedInstall.
Module W:=SourceDiagnosticWorkerResult.
Definition Ref:=T.State(S.RecordState P.Packet)bool.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat).
Definition expected k:=P.computed mode fuel pins ds hash(SourcePredictionLookup.actual ds hash parts)
 (C.slots mode fuel pins ds hash parts)(SourcePublishedCommit.counters ds hash parts)k.
Definition packet states next k:=let r:=V.worker mode fuel pins ds hash parts states k in
 P.make k r(W.goodB ds hash(SourcePredictionLookup.actual ds hash parts)(V.snapshot next)
  (SourcePublishedCommit.counters ds hash parts)k r).
Definition install states(ref:Ref)w k:=match R.take P.Packet w ref with
 |Some(taken,true)=>match V.publish mode fuel pins ds hash parts states w k with
   |Some next=>let q:=packet states next k in
     match R.store P.Packet w q taken with Some stored=>Some(next,stored,q)|None=>None end
   |None=>None end
 |_=>None end.
Lemma packet_exact states next k:0<parts->k<length ds->
 SourceWorkerSlotPrefix.EqualBefore k(V.snapshot states)(C.slots mode fuel pins ds hash parts)->
 SourceWorkerSlotPrefix.EqualBefore(S k)(V.snapshot next)(C.slots mode fuel pins ds hash parts)->
 packet states next k=expected k.
Proof.
 intros Parts Inside Before After;unfold packet,V.worker.
 rewrite(SourceDiagnosticWorkerPrefix.worker mode fuel pins ds hash parts k(V.snapshot states)
  (C.slots mode fuel pins ds hash parts)Parts Inside Before).
 rewrite(SourceDiagnosticGoodPrefix.computed mode fuel pins ds hash parts k
  (C.slots mode fuel pins ds hash parts)(V.snapshot next)(C.slots mode fuel pins ds hash parts)Parts Inside After).
 reflexivity.
Qed.
Theorem complete states ref w k:0<parts->k<length ds->
 nth_error states k=Some(SourcePromiseProtocol.initial V.Slot)->
 SourceWorkerSlotPrefix.EqualBefore k(V.snapshot states)(C.slots mode fuel pins ds hash parts)->
 R.Ready P.Packet(S.Free P.Packet)ref->
 exists next stored,install states ref w k=Some(next,stored,expected k) /\
 R.Ready P.Packet(S.Done P.Packet(expected k))stored /\
 SourceWorkerSlotPrefix.EqualBefore(S k)(V.snapshot next)(C.slots mode fuel pins ds hash parts) /\
 length next=length states /\
 (exists out,nth_error next k=Some out /\ V.read out=Some(W.slotOfRes(P.result(expected k)))) /\
 (forall j,j<>k->nth_error next j=nth_error states j).
Proof.
 intros Parts Inside Initial Before Free.
 destruct(R.take_complete P.Packet w(S.Free P.Packet)ref Free)as[taken[Claim Taken]].
 cbn[S.take fst snd]in Claim,Taken.
 destruct(V.computed_publication mode fuel pins ds hash parts states w k Parts Inside Initial Before)
 as[next[out[Published[At[Read Others]]]]].
 assert(After:SourceWorkerSlotPrefix.EqualBefore(S k)(V.snapshot next)(C.slots mode fuel pins ds hash parts)).
 {intros j Bound;destruct(Nat.eq_dec j k)as[->|Different].
  - transitivity(Some(W.slotOfRes(W.workerRes mode fuel pins ds hash(SourcePredictionLookup.actual ds hash parts)
      (C.slots mode fuel pins ds hash parts)(SourcePublishedCommit.counters ds hash parts)k))).
    + exact(V.observed next k out _ At Read).
    + symmetry;exact(SourceDiagnosticConstructedParallel.publication mode fuel pins ds hash parts Parts k Inside).
  - transitivity(nth_error(V.snapshot states)j).
    + unfold V.snapshot;rewrite !nth_error_map,(Others j Different);reflexivity.
    + apply Before;lia. }
 pose proof(packet_exact states next k Parts Inside Before After)as Packet.
 destruct(R.store_complete P.Packet w(expected k)(S.Taken P.Packet)taken Taken)as[stored[Stored Ready]].
 exists next,stored;split.
 - unfold install;rewrite Claim,Published,Packet,Stored;reflexivity.
 - split;[exact Ready|split;[exact After|split]].
   + exact(SourcePromiseSlots.publish_size V.Slot w k(W.slotOfRes(V.worker mode fuel pins ds hash parts states k))states next Published).
   + split;[exists out;split;[exact At|exact Read]|exact Others].
Qed.
End Program.
End SourceDiagnosticInstallPublication.
Print Assumptions SourceDiagnosticInstallPublication.complete.
