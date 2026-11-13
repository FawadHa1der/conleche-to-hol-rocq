(** Existing logical ID bindings force a successful nonempty actual probe to
    be a hit. This follows from the proved miss path and reachability, not
    from an assumed completeness contract on the finder. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaMemoProbe
  AguaLArenaMemoFindFunction AguaLArenaMemoLogicalMiss AguaLFrontIdSparseRelation.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaMemoProbe
  AguaLArenaMemoFindFunction AguaLArenaMemoLogicalMiss AguaLFrontIdSparseRelation.
Unset Implicit Arguments.
Module AguaLFrontSparsePresent.
Local Opaque U W add mul eqb.
Theorem front_sparse_present schema m sparse key prior :
  FrontSparseRelation schema m sparse -> key<>tombstone -> sparse key=Some prior ->
  memoFindModel schema m key (W 0)<>[] ->
  exists slot steps,memoFindModel schema m key (W 0)=[W 1;slot;steps].
Proof.
  intros Relation Allowed Present Nonempty.
  pose proof (memo_probe_outcome (words m (tier0 (memoArray schema))) key (W 0)
    (memoStamp schema m) (memoBase schema m) (memoCount schema m)
    (memoHome key (W 0) (memoCount schema m)) (W 0)) as Outcome.
  fold (memoFindModel schema m key (W 0)) in Outcome.
  destruct Outcome as [Empty|[slot [steps [Miss|Hit]]]];[contradiction| |exists slot,steps;exact Hit].
  pose proof (memo_model_miss word word schema frontIdCodec FrontHandleValue m sparse key (W 0) slot steps
    Relation (conj Allowed eq_refl) Miss) as Missing.
  change (sparse key=None) in Missing;congruence.
Qed.
Print Assumptions front_sparse_present.
End AguaLFrontSparsePresent.
