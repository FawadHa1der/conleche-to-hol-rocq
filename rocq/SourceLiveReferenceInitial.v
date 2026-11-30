(** Live.new allocates distinct indexed zero-valued references. Both
    enabled worker arrays and the empty progress-disabled arrays satisfy
    the concrete timing wrapper's model and caller-availability conditions. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceLiveReferenceArray SourceLiveReferenceWrites SourcePoolLive SourceTypedRefProtocol SourceTypedRefGetCall SourceParallelInstallTiming.
Unset Implicit Arguments.
Module SourceLiveReferenceInitial.
Definition initial workers:=SourceLiveReferenceWrites.mkState
 (repeat(@SourceTypedRefProtocol.initial nat unit 0)workers)(repeat(@SourceTypedRefProtocol.initial nat unit 0)workers).
Lemma array_model workers:SourceLiveReferenceArray.Model(repeat 0 workers)(repeat(@SourceTypedRefProtocol.initial nat unit 0)workers).
Proof. induction workers;constructor;[apply SourceTypedRefProtocol.initial_good|exact IHworkers]. Qed.
Lemma array_ready workers who:SourceLiveReferenceArray.Ready who(repeat(@SourceTypedRefProtocol.initial nat unit 0)workers).
Proof.
 intros index cell At;apply nth_error_In in At;apply repeat_spec in At;subst cell;left;reflexivity.
Qed.
Theorem initialized workers:SourceLiveReferenceWrites.Model(SourcePoolLive.initial workers)(initial workers).
Proof. split;apply array_model. Qed.
Theorem available workers who:SourceLiveReferenceWrites.Ready who(initial workers).
Proof. split;apply array_ready. Qed.
Theorem guard workers:SourceParallelInstallTiming.enabled(initial workers)=(0<?workers).
Proof. unfold SourceParallelInstallTiming.enabled,initial;cbn[SourceLiveReferenceWrites.current];rewrite repeat_length;reflexivity. Qed.
End SourceLiveReferenceInitial.
Print Assumptions SourceLiveReferenceInitial.initialized.
Print Assumptions SourceLiveReferenceInitial.available.
