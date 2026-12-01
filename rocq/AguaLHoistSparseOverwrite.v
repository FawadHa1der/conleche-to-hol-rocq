(** Hoist specialization of the checked sparse memo proof. Payloads
    range over complete machine words, as required for source positions. *)
(** Overwriting an existing sparse ID value preserves the complete logical
    memo relation, including unique keys and all probe-reachability witnesses. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoGeometry AguaLArenaMemoValueWrite AguaLHoistMemoRelation AguaLFrontTableOverwrite.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoGeometry AguaLArenaMemoValueWrite AguaLHoistMemoRelation AguaLFrontTableOverwrite.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistSparseOverwrite.
Local Opaque U W.
Lemma hoist_memo_region_slot_small schema m j : MemoRegionOK schema m -> InRegion (memoBase schema m) (memoCount schema m) j ->
  U j<4611686018427387904.
Proof.
  intros [[Zero|[Base End]] Rest] [Lo Hi].
  - lia.
  - pose proof (U_range (len64 m (tier0 (memoArray schema)))) as Range.
    assert (Limit:memoSlots schema m<4611686018427387904).
    { unfold memoSlots;apply Z.div_lt_upper_bound;unfold wordModulus in *;lia. }
    lia.
Qed.
Theorem hoist_sparse_overwrite schema m sparse key slot value :
  memoArray schema<>1%nat -> HoistSparseRelation schema m sparse ->
  InRegion (memoBase schema m) (memoCount schema m) slot ->
  memoSlotStamp schema m slot=memoStamp schema m -> memoKey1 schema m slot=key -> memoKey2 schema m slot=W 0 ->
  key<>tombstone -> U value<wordModulus ->
  bound (memoAddress slot 3) (words m (tier0 (memoArray schema)))=true ->
  HoistSparseRelation schema (memoSetValue schema m slot value) (bindFront sparse key value).
Proof.
  intros Ctl [Room [Nonzero [Region [At [Unique Reach]]]]] Inside Live Key1 Key2 Allowed Fits Bound.
  assert (SlotSmall:=hoist_memo_region_slot_small schema m slot Region Inside).
  destruct (At slot Inside Live ltac:(rewrite Key1;exact Allowed)) as [SlotValid [old [Old OldValue]]].
  change (sparse (memoKey1 schema m slot)=Some old) in Old;rewrite Key1 in Old.
  destruct (memo_value_write_layout schema m slot value Ctl) as [Stamp [Base [Count Slots]]].
  unfold HoistSparseRelation,MemoRelation;split;[rewrite memo_value_write_size;exact Room|].
  split;[rewrite Stamp;exact Nonzero|split;[apply memo_value_write_region;assumption|]].
  unfold MemoAt;rewrite Stamp,Base,Count;split.
  - intros j InJ LiveJ AllowedJ;rewrite memo_value_write_stamp in LiveJ;rewrite memo_value_write_key1 in AllowedJ.
    rewrite memo_value_write_key1,memo_value_write_key2.
    destruct (At j InJ LiveJ AllowedJ) as [Valid [prior [Found Reading]]].
    split;[exact Valid|].
    change (exists v,bindFront sparse key value (memoKey1 schema m j)=Some v /\
      HoistWordValue (memoSetValue schema m slot value) (memoValue schema (memoSetValue schema m slot value) j) v).
    destruct (eqb j slot) eqn:Same.
    + apply eqb_spec in Same;subst j;exists value;rewrite Key1;unfold bindFront;rewrite X64Words.eqb_refl.
      split;[reflexivity|unfold HoistWordValue;rewrite memo_value_write_same by exact Bound;exact (conj eq_refl Fits)].
    + apply eqb_false in Same.
      assert (Different:memoKey1 schema m j<>key).
      { intro Equal;apply Same.
        change (memoKey1 schema m j<>tombstone /\ memoKey2 schema m j=W 0) in Valid.
        apply (Unique j slot InJ Inside LiveJ Live AllowedJ);[rewrite Key1;exact Equal|rewrite Key2;exact (proj2 Valid)]. }
      exists prior;unfold bindFront;rewrite (proj2 (eqb_false _ _) Different).
      split;[exact Found|].
      unfold HoistWordValue in *;rewrite memo_value_write_other;[exact Reading|exact SlotSmall|exact (hoist_memo_region_slot_small schema m j Region InJ)|congruence].
  - split.
    + intros j j' InJ InJ' LiveJ LiveJ' AllowedJ Same1 Same2.
      rewrite memo_value_write_stamp in LiveJ,LiveJ';rewrite memo_value_write_key1 in AllowedJ.
      repeat rewrite memo_value_write_key1 in Same1.
      repeat rewrite memo_value_write_key2 in Same2.
      exact (Unique j j' InJ InJ' LiveJ LiveJ' AllowedJ Same1 Same2).
    + intros x v Updated.
      assert (Previous:exists prior,sparse x=Some prior).
      { unfold bindFront in Updated;destruct (eqb x key) eqn:Same.
        - apply eqb_spec in Same;subst x;exists old;exact Old.
        - exists v;exact Updated. }
      destruct Previous as [prior Previous].
      destruct (Reach x prior Previous) as [Decode [NotTomb [distance [AtSlot [K1 [K2 Earlier]]]]]].
      split;[exact Decode|split;[exact NotTomb|exists distance]].
      rewrite memo_value_write_stamp,memo_value_write_key1,memo_value_write_key2.
      split;[exact AtSlot|split;[exact K1|split;[exact K2|]]].
      intros earlier Before;rewrite memo_value_write_stamp;exact (Earlier earlier Before).
Qed.
Print Assumptions hoist_sparse_overwrite.
End AguaLHoistSparseOverwrite.
