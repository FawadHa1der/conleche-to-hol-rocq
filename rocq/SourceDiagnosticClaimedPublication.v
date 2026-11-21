(** installAndPublish after the caller's successful tryTake. Keeping the
    claim outside this body matches both workerLoop and commitLoop, so
    commit's self-install path never claims the same record twice. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceDiagnosticInstallPacket SourceDiagnosticInstallPublication SourceDiagnosticPromiseView
 SourceInstallRecordCalls SourceInstallRecordState SourcePromiseProtocol SourcePromiseSlots SourceWorkerSlotPrefix
 SourceDiagnosticConstructedInstall SourceDiagnosticConstructedParallel SourceDiagnosticWorkerResult SourcePredictionLookup SourcePublishedCommit.
Unset Implicit Arguments.
Module SourceDiagnosticClaimedPublication.
Module I:=SourceDiagnosticInstallPublication.
Module V:=SourceDiagnosticPromiseView.
Module P:=SourceDiagnosticInstallPacket.
Module W:=SourceDiagnosticWorkerResult.
Module R:=SourceInstallRecordCalls.
Module S:=SourceInstallRecordState.
Module C:=SourceDiagnosticConstructedInstall.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat).
Definition run states taken owner k:=match V.publish mode fuel pins ds hash parts states owner k with
 |None=>None|Some next=>let q:=I.packet mode fuel pins ds hash parts states next k in
   match R.store P.Packet owner q taken with None=>None|Some stored=>Some(next,stored,q)end end.
Theorem claim_split states ref owner k:
 I.install mode fuel pins ds hash parts states ref owner k=match R.take P.Packet owner ref with
 |Some(taken,true)=>run states taken owner k|_=>None end.
Proof. reflexivity. Qed.
Theorem complete states taken owner k:0<parts->k<length ds->
 nth_error states k=Some(SourcePromiseProtocol.initial V.Slot)->
 SourceWorkerSlotPrefix.EqualBefore k(V.snapshot states)(C.slots mode fuel pins ds hash parts)->
 R.Ready P.Packet(S.Taken P.Packet)taken->exists next stored,
 run states taken owner k=Some(next,stored,I.expected mode fuel pins ds hash parts k) /\
 R.Ready P.Packet(S.Done P.Packet(I.expected mode fuel pins ds hash parts k))stored /\
 SourceWorkerSlotPrefix.EqualBefore(S k)(V.snapshot next)(C.slots mode fuel pins ds hash parts) /\
 length next=length states /\
 (exists out,nth_error next k=Some out /\ V.read out=Some(W.slotOfRes(P.result(I.expected mode fuel pins ds hash parts k)))) /\
 (forall j,j<>k->nth_error next j=nth_error states j).
Proof.
 intros Parts Inside Initial Before Taken.
 destruct(V.computed_publication mode fuel pins ds hash parts states owner k Parts Inside Initial Before)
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
 pose proof(I.packet_exact mode fuel pins ds hash parts states next k Parts Inside Before After)as Packet.
 destruct(R.store_complete P.Packet owner(I.expected mode fuel pins ds hash parts k)(S.Taken P.Packet)taken Taken)
 as[stored[Stored Ready]].
 exists next,stored;split;[unfold run;rewrite Published,Packet,Stored;reflexivity|].
 split;[exact Ready|split;[exact After|split]].
 - exact(SourcePromiseSlots.publish_size V.Slot owner k(W.slotOfRes(V.worker mode fuel pins ds hash parts states k))states next Published).
 - split;[exists out;split;[exact At|exact Read]|exact Others].
Qed.
End Program.
End SourceDiagnosticClaimedPublication.
Print Assumptions SourceDiagnosticClaimedPublication.complete.
