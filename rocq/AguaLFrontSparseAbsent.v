(** A successful nonempty actual probe of an unbound ID must be a miss;
    a hit would contradict the proved physical-to-logical value recovery. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaMemoProbe
  AguaLArenaMemoFindFunction AguaLArenaMemoLogicalHit AguaLFrontIdSparseRelation.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaMemoProbe
  AguaLArenaMemoFindFunction AguaLArenaMemoLogicalHit AguaLFrontIdSparseRelation.
Unset Implicit Arguments.
Module AguaLFrontSparseAbsent.
Local Opaque U W add mul eqb.
Theorem front_sparse_absent schema m sparse key :
  FrontSparseRelation schema m sparse -> key<>tombstone -> sparse key=None ->
  memoFindModel schema m key (W 0)<>[] ->
  exists slot steps,memoFindModel schema m key (W 0)=[W 0;slot;steps].
Proof.
  intros Relation Allowed Absent Nonempty.
  pose proof (memo_probe_outcome (words m (tier0 (memoArray schema))) key (W 0)
    (memoStamp schema m) (memoBase schema m) (memoCount schema m)
    (memoHome key (W 0) (memoCount schema m)) (W 0)) as Outcome.
  fold (memoFindModel schema m key (W 0)) in Outcome.
  destruct Outcome as [Empty|[slot [steps [Miss|Hit]]]];[contradiction|exists slot,steps;exact Miss|].
  destruct (memo_model_hit word word schema frontIdCodec FrontHandleValue m sparse key (W 0) slot steps Relation Allowed Hit)
    as [value [Found Read]].
  change (sparse key=Some value) in Found;congruence.
Qed.
Print Assumptions front_sparse_absent.
End AguaLFrontSparseAbsent.
