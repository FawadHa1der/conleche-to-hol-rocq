(** Hoist specialization of the checked sparse memo proof. Payloads
    range over complete machine words, as required for source positions. *)
(** A fresh record at the slot returned by the actual miss extends the full
    sparse ID relation. Existing collision chains and uniqueness are retained. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoFindFunction AguaLArenaMemoLogicalMiss AguaLArenaMemoMissSlot
  AguaLArenaMemoFreshMemory AguaLArenaMemoFreshFrame AguaLArenaMemoRecordBounds
  AguaLArenaMemoFreshObservations AguaLArenaMemoFreshRegion AguaLHoistMemoRelation
  AguaLFrontTableOverwrite AguaLHoistSparseOverwrite.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoFindFunction AguaLArenaMemoLogicalMiss AguaLArenaMemoMissSlot
  AguaLArenaMemoFreshMemory AguaLArenaMemoFreshFrame AguaLArenaMemoRecordBounds
  AguaLArenaMemoFreshObservations AguaLArenaMemoFreshRegion AguaLHoistMemoRelation
  AguaLFrontTableOverwrite AguaLHoistSparseOverwrite.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistSparseInsert.
Local Opaque U W add mul eqb.
Theorem hoist_sparse_insert schema m sparse key slot steps value count :
  memoArray schema<>1%nat -> HoistSparseRelation schema m sparse -> key<>tombstone -> U value<wordModulus ->
  memoFindModel schema m key (W 0)=[W 0;slot;steps] ->
  HoistSparseRelation schema (memoFreshMemory schema m slot (memoStamp schema m) key (W 0) value count)
    (bindFront sparse key value).
Proof.
  intros Ctl Relation Allowed Fits Miss.
  pose proof (memo_model_miss word word schema hoistWordCodec HoistWordValue m sparse key (W 0) slot steps
    Relation (conj Allowed eq_refl) Miss) as Missing;change (sparse key=None) in Missing.
  destruct Relation as [Room [Epoch [Region [At [Unique Reach]]]]].
  destruct (memo_model_miss_slot schema m key (W 0) slot steps Region Miss)
    as [Positive [Inside [Free [distance [Slot Path]]]]].
  destruct (memo_region_record_bounds schema m slot Region Inside) as [Small Bounds].
  set (final:=memoFreshMemory schema m slot (memoStamp schema m) key (W 0) value count).
  destruct (memo_fresh_layout schema m slot (memoStamp schema m) key (W 0) value count Ctl Small)
    as [Stamp [Base [Count Slots]]].
  fold final in Stamp,Base,Count,Slots.
  destruct (memo_fresh_here schema m slot (memoStamp schema m) key (W 0) value count Ctl Bounds)
    as [Here [Key1 [Key2 Value]]];fold final in Here,Key1,Key2,Value.
  assert (Other:forall j,InRegion (memoBase schema m) (memoCount schema m) j -> j<>slot ->
    memoSlotStamp schema final j=memoSlotStamp schema m j /\ memoKey1 schema final j=memoKey1 schema m j /\
    memoKey2 schema final j=memoKey2 schema m j /\ memoValue schema final j=memoValue schema m j).
  { intros j InJ Different;apply memo_fresh_elsewhere;try assumption;[exact (proj2 Small)|exact (hoist_memo_region_slot_small schema m j Region InJ)|congruence]. }
  assert (PreserveLive:forall j,InRegion (memoBase schema m) (memoCount schema m) j ->
    memoSlotStamp schema m j=memoStamp schema m -> memoSlotStamp schema final j=memoStamp schema m).
  { intros j InJ Live;destruct (eqb j slot) eqn:Same;[apply eqb_spec in Same;subst j;exact Here|].
    apply eqb_false in Same;rewrite (proj1 (Other j InJ Same));exact Live. }
  assert (OldDifferent:forall j,InRegion (memoBase schema m) (memoCount schema m) j ->
    memoSlotStamp schema m j=memoStamp schema m -> memoKey1 schema m j=key -> False).
  { intros j InJ Live K1;destruct (At j InJ Live ltac:(rewrite K1;exact Allowed)) as [_ [old [Found Read]]].
    change (sparse (memoKey1 schema m j)=Some old) in Found;rewrite K1,Missing in Found;discriminate. }
  unfold HoistSparseRelation,MemoRelation;split;[unfold final;rewrite memo_fresh_size;exact Room|].
  split;[rewrite Stamp;exact Epoch|split;[apply memo_fresh_region;assumption|]].
  unfold MemoAt;rewrite Stamp,Base,Count;split.
  - intros j InJ LiveJ AllowedJ;destruct (eqb j slot) eqn:Same.
    + apply eqb_spec in Same;subst j;rewrite Key1,Key2,Value.
      split;[exact (conj Allowed eq_refl)|exists value;change (bindFront sparse key value key=Some value /\ HoistWordValue final value value)].
      unfold bindFront;rewrite X64Words.eqb_refl;exact (conj eq_refl (conj eq_refl Fits)).
    + apply eqb_false in Same;destruct (Other j InJ Same) as [OldStamp [OldKey1 [OldKey2 OldValue]]].
      rewrite OldStamp in LiveJ;rewrite OldKey1 in AllowedJ;rewrite OldKey1,OldKey2,OldValue.
      destruct (At j InJ LiveJ AllowedJ) as [Valid [old [Found Read]]];split;[exact Valid|exists old].
      change (bindFront sparse key value (memoKey1 schema m j)=Some old /\ HoistWordValue final (memoValue schema m j) old).
      unfold bindFront;rewrite (proj2 (eqb_false _ _) (OldDifferent j InJ LiveJ));exact (conj Found Read).
  - split.
    + intros j j' InJ InJ' LiveJ LiveJ' AllowedJ Same1 Same2.
      destruct (eqb j slot) eqn:J;destruct (eqb j' slot) eqn:J'.
      * apply eqb_spec in J,J';congruence.
      * apply eqb_spec in J;subst j;apply eqb_false in J';destruct (Other j' InJ' J') as [OldStamp [OldKey1 Rest]].
        rewrite OldStamp in LiveJ';rewrite Key1,OldKey1 in Same1;exfalso;exact (OldDifferent j' InJ' LiveJ' (eq_sym Same1)).
      * apply eqb_spec in J';subst j';apply eqb_false in J;destruct (Other j InJ J) as [OldStamp [OldKey1 Rest]].
        rewrite OldStamp in LiveJ;rewrite Key1,OldKey1 in Same1;exfalso;exact (OldDifferent j InJ LiveJ Same1).
      * apply eqb_false in J,J';destruct (Other j InJ J) as [OldStamp [OldKey1 [OldKey2 Rest]]].
        destruct (Other j' InJ' J') as [OldStamp' [OldKey1' [OldKey2' Rest']]].
        rewrite OldStamp in LiveJ;rewrite OldStamp' in LiveJ';rewrite OldKey1 in AllowedJ.
        rewrite OldKey1,OldKey1' in Same1;rewrite OldKey2,OldKey2' in Same2.
        exact (Unique j j' InJ InJ' LiveJ LiveJ' AllowedJ Same1 Same2).
    + intros x v Updated;change (x=x /\ x<>tombstone /\ exists d,
        memoSlotStamp schema final (memoRun (memoBase schema m) (memoCount schema m) x (W 0) d)=memoStamp schema m /\
        memoKey1 schema final (memoRun (memoBase schema m) (memoCount schema m) x (W 0) d)=x /\
        memoKey2 schema final (memoRun (memoBase schema m) (memoCount schema m) x (W 0) d)=W 0 /\
        forall e,(e<d)%nat -> memoSlotStamp schema final (memoRun (memoBase schema m) (memoCount schema m) x (W 0) e)=memoStamp schema m).
      split;[reflexivity|];unfold bindFront in Updated;destruct (eqb x key) eqn:Same.
      * apply eqb_spec in Same;subst x;split;[exact Allowed|exists distance].
        rewrite <-Slot;split;[exact Here|split;[exact Key1|split;[exact Key2|]]].
        intros earlier Before;apply PreserveLive;[apply memo_run_region;assumption|exact (Path earlier Before)].
      * destruct (Reach x v Updated) as [_ [NotTomb [d [Live [K1 [K2 Earlier]]]]]].
        change (x<>tombstone) in NotTomb;split;[exact NotTomb|exists d].
        change (memoSlotStamp schema m (memoRun (memoBase schema m) (memoCount schema m) x (W 0) d)=memoStamp schema m) in Live.
        assert (InD:=memo_run_region schema m x (W 0) d Region Positive).
        assert (Different:memoRun (memoBase schema m) (memoCount schema m) x (W 0) d<>slot) by (intro Equal;rewrite Equal in Live;contradiction).
        destruct (Other _ InD Different) as [OldStamp [OldKey1 [OldKey2 Rest]]].
        rewrite OldStamp,OldKey1,OldKey2;split;[exact Live|split;[exact K1|split;[exact K2|]]].
        intros e Before;apply PreserveLive;[apply memo_run_region;assumption|exact (Earlier e Before)].
Qed.
Print Assumptions hoist_sparse_insert.
End AguaLHoistSparseInsert.
