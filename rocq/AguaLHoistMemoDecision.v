(** The complete actual nonempty probe decides the represented hoist map;
    both miss and hit recover source-level meaning from the logical table. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoRelation
 AguaLArenaMemoProbe AguaLArenaMemoFindFunction AguaLArenaMemoLogicalHit AguaLArenaMemoLogicalMiss AguaLHoistMemoRelation.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoRelation
 AguaLArenaMemoProbe AguaLArenaMemoFindFunction AguaLArenaMemoLogicalHit AguaLArenaMemoLogicalMiss AguaLHoistMemoRelation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistMemoDecision.
Local Opaque U W add mul eqb.
Theorem decision schema m table key:
 HoistSparseRelation schema m table->key<>tombstone->memoFindModel schema m key(W 0)<>[]->
 exists slot steps,
 (memoFindModel schema m key(W 0)=[W 0;slot;steps]/\table key=None)\/
 (memoFindModel schema m key(W 0)=[W 1;slot;steps]/\exists value,table key=Some value/\memoValue schema m slot=value).
Proof.
 intros Relation Allowed Nonempty.
 pose proof(memo_probe_outcome(words m(tier0(memoArray schema)))key(W 0)(memoStamp schema m)(memoBase schema m)
 (memoCount schema m)(memoHome key(W 0)(memoCount schema m))(W 0))as Outcome.
 fold(memoFindModel schema m key(W 0))in Outcome.
 destruct Outcome as[Empty|[slot[steps[Miss|Hit]]]];[contradiction| |].
 - exists slot,steps;left;split;[exact Miss|].
   exact(memo_model_miss word word schema hoistWordCodec HoistWordValue m table key(W 0)slot steps Relation(conj Allowed eq_refl)Miss).
 - exists slot,steps;right;split;[exact Hit|].
   destruct(memo_model_hit word word schema hoistWordCodec HoistWordValue m table key(W 0)slot steps Relation Allowed Hit)
   as[value[Found[Read Fits]]];exists value;exact(conj Found Read).
Qed.
End AguaLHoistMemoDecision.
Print Assumptions AguaLHoistMemoDecision.decision.
