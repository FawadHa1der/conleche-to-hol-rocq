(** Construct the preallocated slot array by actual worker evaluation and
    computed promise resolution. Earlier-slot readiness follows by record
    induction; it is not a supplied publication/fixed-point witness. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourcePromiseProtocol SourcePromiseSlots SourceDiagnosticPromiseView
 SourceDiagnosticConstructedInstall SourceDiagnosticConstructedParallel SourceDiagnosticWorkerResult SourceWorkerSlotPrefix.
From ConLeche Require Import CachedInstallDriver SourceDiagnosticParallelCommit SourceDiagnosticInstallFold
 SourceDiagnosticComplete SourcePredictionLookup SourcePublishedCommit SourceConstructedParallel.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticPromiseConstruction.
Module P:=SourcePromiseProtocol.
Module S:=SourcePromiseSlots.
Module V:=SourceDiagnosticPromiseView.
Module C:=SourceDiagnosticConstructedInstall.
Lemma repeat_at A(value:A)n:forall j,j<n->nth_error(repeat value n)j=Some value.
Proof. induction n;intros[|j]Inside;cbn[repeat nth_error];try lia;try reflexivity;apply IHn;lia. Qed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat).
Definition initial:=S.chunk V.Slot 0(length ds).
Definition publish states k:=V.publish mode fuel pins ds hash parts states k k.
Fixpoint build k:option(list(P.State V.Slot)):=match k with
 |0=>Some initial|S k=>match build k with None=>None|Some states=>publish states k end end.
Definition Ready k states:=length states=length ds /\
 SourceWorkerSlotPrefix.EqualBefore k(V.snapshot states)(C.slots mode fuel pins ds hash parts) /\
 (forall j,j<k->exists state value,nth_error states j=Some state /\ V.read state=Some value) /\
 (forall j,k<=j->j<length ds->nth_error states j=Some(P.initial V.Slot)).
Lemma initial_ready:Ready 0 initial.
Proof.
 split;[unfold initial,S.chunk;rewrite repeat_length;lia|].
 split;[intros j Inside;lia|].
 split;[intros j Inside;lia|].
 intros j After Inside;unfold initial,S.chunk;apply repeat_at;lia.
Qed.
Theorem complete:0<parts->forall k,k<=length ds->exists states,build k=Some states /\ Ready k states.
Proof.
 intro Parts;induction k as[|k IH];intro Bound.
 - exists initial;split;[reflexivity|exact initial_ready].
 - destruct(IH ltac:(lia))as[states[Built[Size[Past[Settled Future]]]]].
   assert(Inside:k<length ds)by lia.
   destruct(V.computed_publication mode fuel pins ds hash parts states k k Parts Inside
     (Future k(Nat.le_refl k)Inside)Past)as[next[out[Published[At[Read Others]]]]].
   exists next;split;[cbn[build];rewrite Built;exact Published|].
   split.
   + rewrite <-(S.publish_size V.Slot k k(V.W.slotOfRes(V.worker mode fuel pins ds hash parts states k))states next Published)in Size;exact Size.
   + split.
     * intros j Before;destruct(Nat.eq_dec j k)as[->|Different].
       -- transitivity(Some(V.W.slotOfRes(V.W.workerRes mode fuel pins ds hash
          (SourcePredictionLookup.SourcePredictionLookup.actual ds hash parts)(C.slots mode fuel pins ds hash parts)
          (SourcePublishedCommit.SourcePublishedCommit.counters ds hash parts)k))).
          ++ exact(V.observed next k out _ At Read).
          ++ symmetry;exact(SourceDiagnosticConstructedParallel.publication mode fuel pins ds hash parts Parts k Inside).
       -- transitivity(nth_error(V.snapshot states)j).
          ++ unfold V.snapshot;rewrite !nth_error_map,(Others j Different);reflexivity.
          ++ apply Past;lia.
     * split.
       -- intros j Before;destruct(Nat.eq_dec j k)as[->|Different].
          ++ eexists;eexists;split;[exact At|exact Read].
          ++ destruct(Settled j ltac:(lia))as[state[value[Old Seen]]].
             exists state,value;split;[rewrite Others by exact Different;exact Old|exact Seen].
       -- intros j After InRange;rewrite Others by lia;apply Future;lia.
Qed.
Theorem all_slots:0<parts->exists states,build(length ds)=Some states /\
 V.snapshot states=C.slots mode fuel pins ds hash parts /\
 (forall k,k<length ds->exists state value,nth_error states k=Some state /\ V.read state=Some value).
Proof.
 intro Parts;destruct(complete Parts(length ds)(Nat.le_refl _))as[states[Built[Size[Past[Settled Future]]]]].
 exists states;split;[exact Built|].
 assert(Equal:V.snapshot states=C.slots mode fuel pins ds hash parts).
 {apply nth_error_ext;intro k;destruct(Nat.lt_ge_cases k(length ds))as[Inside|Outside].
  - apply Past;exact Inside.
  - assert(Left:nth_error(V.snapshot states)k=None).
    {apply nth_error_None;unfold V.snapshot;rewrite length_map,Size;lia. }
    assert(Right:nth_error(C.slots mode fuel pins ds hash parts)k=None).
    {apply nth_error_None;unfold C.slots,SourceConstructedSlots.SourceConstructedSlots.all;
     rewrite SourceConstructedSlots.SourceConstructedSlots.size;lia. }
    rewrite Left,Right;reflexivity. }
 split;[exact Equal|exact Settled].
Qed.
Theorem committed:0<parts->exists states,build(length ds)=Some states /\
 SourceDiagnosticParallelCommit.run mode fuel pins ds hash(SourcePredictionLookup.actual ds hash parts)
  (V.snapshot states)(SourcePublishedCommit.counters ds hash parts)(SourceConstructedParallel.replies ds)=
 SourceDiagnosticParallelCommit.Verdict(SourceDiagnosticInstallFold.install
  (SourceDiagnosticComplete.step mode fuel pins)ds CachedInstallDriver.initial).
Proof.
 intro Parts;destruct(all_slots Parts)as[states[Built[Slots Reads]]].
 exists states;split;[exact Built|rewrite Slots].
 exact(SourceDiagnosticConstructedParallel.exact mode fuel pins ds hash parts Parts).
Qed.
End Program.
End SourceDiagnosticPromiseConstruction.
Print Assumptions SourceDiagnosticPromiseConstruction.complete.
Print Assumptions SourceDiagnosticPromiseConstruction.all_slots.
Print Assumptions SourceDiagnosticPromiseConstruction.committed.
