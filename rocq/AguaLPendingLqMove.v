(** The rehash loop copies both keys literally. A relocation may
    change the physical position, but the source is always a live slot
    of the old region. No recovered single-key sparse map is needed. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaGrowthFrame
  AguaLArenaSlots AguaLArenaProbe AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoGrowBounds AguaLArenaMemoRange AguaLArenaMemoSlotFree
  AguaLArenaMemoMoveMemory AguaLArenaMemoMoveObservations AguaLArenaMemoMoveFrame
  AguaLArenaMemoFreshRegion AguaLArenaMemoProbe AguaLArenaMemoRehashModel
  AguaLFrontMemoRehashInvariant AguaLFrontMemoRehashFacts
  AguaLPendingLevelMemo AguaLPendingLqSlots.
Import ListNotations X64Words AguaL AguaLArenaGrowthFrame
  AguaLArenaSlots AguaLArenaProbe AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoGrowBounds AguaLArenaMemoRange AguaLArenaMemoSlotFree
  AguaLArenaMemoMoveMemory AguaLArenaMemoMoveObservations AguaLArenaMemoMoveFrame
  AguaLArenaMemoFreshRegion AguaLArenaMemoProbe AguaLArenaMemoRehashModel
  AguaLFrontMemoRehashInvariant AguaLFrontMemoRehashFacts
  AguaLPendingLevelMemo AguaLPendingLqSlots.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingLqMove.

Local Opaque U W add mul eqb.

Definition Moving old names levels z base count m :=
  GrowthFrame (tier0 (memoArray schema)) old m /\
  (forall j, U j < memoSlots schema old ->
    (U j < U base \/ U base + U count <= U j) -> MemoRecordEqual schema m old j) /\
  (forall j, U j < memoSlots schema old ->
    U (memoSlotStamp schema m j) <= U (memoStamp schema old)) /\
  At m names levels z (memoStamp schema old) base count.

Lemma empty old names levels z base count :
  MemoRegionOK schema old ->
  U base = U (memoBase schema old) + U (memoCount schema old) ->
  MemoRange (memoArray schema) old base count ->
  Moving old names levels z base count old.
Proof.
  intros [_ [Stamps [Above _]]] Base [_ [_ End]].
  split; [apply growth_frame_refl|].
  split; [intros; repeat split; reflexivity|]. split; [exact Stamps|].
  intros j [Lower Upper] Live. exfalso.
  exact (Above j ltac:(lia) ltac:(unfold memoSlots; lia) Live).
Qed.

Lemma move old names levels z base count cursor m slot steps :
  Valid old names levels z ->
  U base = U (memoBase schema old) + U (memoCount schema old) ->
  MemoRange (memoArray schema) old base count ->
  U (memoBase schema old) <= U cursor -> U cursor < U base ->
  Moving old names levels z base count m ->
  memoRehashLive (memoArray schema) m (memoStamp schema old) cursor = true ->
  memoSlotProbe (memoArray schema) m (memoKey1 schema m cursor)
    (memoKey2 schema m cursor) (memoStamp schema old) base count = [W 0;slot;steps] ->
  Moving old names levels z base count
    (memoMoveMemory (memoArray schema) m slot (memoStamp schema old)
      (memoKey1 schema m cursor) (memoKey2 schema m cursor) (memoValue schema m cursor)).
Proof.
  intros [_ Old] Base Range Lower Before (Frame & Outside & Stamps & Good) IsLive Free.
  pose proof (proj1 (memo_rehash_live_spec schema m (memoStamp schema old) cursor)
    IsLive) as [Live _].
  assert (Physical : forall j, U j < U base + U count -> U j < memoSlots schema old).
  { intros j Upper. unfold memoSlots. destruct Range as [_ [_ End]]. lia. }
  assert (Source : New names levels z (memoKey1 schema m cursor)
      (memoKey2 schema m cursor) (memoValue schema m cursor)).
  { pose proof (proj1 (proj2 Range)) as Positive.
    assert (Here : U cursor < memoSlots schema old).
    { apply Physical. lia. }
    destruct (Outside cursor Here (or_introl Before))
      as (S & K1 & K2 & V).
    rewrite S in Live. rewrite K1,K2,V.
    exact (Old cursor ltac:(unfold InRegion; lia) Live). }
  pose proof (memo_range_frame _ _ _ _ _ Frame Range) as Current.
  destruct (memo_slot_free schema m (memoStamp schema old) base count
    (memoKey1 schema m cursor) (memoKey2 schema m cursor) slot steps Current Free)
    as [Inside _].
  pose proof (memo_range_small _ _ _ _ _ Current Inside) as Slot.
  pose proof (memo_range_record _ _ _ _ _ Current Inside) as Bounds.
  set (t := memoMoveMemory (memoArray schema) m slot (memoStamp schema old)
    (memoKey1 schema m cursor) (memoKey2 schema m cursor) (memoValue schema m cursor)).
  destruct (memo_move_here schema m slot (memoStamp schema old) (memoKey1 schema m cursor)
    (memoKey2 schema m cursor) (memoValue schema m cursor) Bounds)
    as (Here & First & Second & Value). fold t in Here,First,Second,Value.
  assert (Others : forall j, U j < memoSlots schema old -> slot <> j ->
      MemoRecordEqual schema t m j).
  { intros j Bound Different. apply memo_move_elsewhere.
    - exact (proj2 Slot).
    - exact (memo_storage_slot_small schema old j Bound).
    - exact Different. }
  split; [eapply growth_frame_trans; [exact Frame|apply memo_move_frame]|].
  split.
  - intros j Bound Side.
    assert (Different : slot <> j).
    { intro Equal. subst j. unfold InRegion in Inside. destruct Side; lia. }
    destruct (Others j Bound Different) as (S & K1 & K2 & V).
    unfold MemoRecordEqual. rewrite S,K1,K2,V. exact (Outside j Bound Side).
  - split.
    + intros j Bound. destruct (eqb slot j) eqn:Same.
      * apply eqb_spec in Same. subst j. rewrite Here. lia.
      * apply eqb_false in Same. rewrite (proj1 (Others j Bound Same)).
        exact (Stamps j Bound).
    + intros j Region Stamp. destruct (eqb slot j) eqn:Same.
      * apply eqb_spec in Same. subst j. rewrite First,Second,Value. exact Source.
      * apply eqb_false in Same. destruct (Others j (Physical j (proj2 Region)) Same)
          as (S & K1 & K2 & V).
        rewrite S in Stamp. rewrite K1,K2,V. exact (Good j Region Stamp).
Qed.
End AguaLPendingLqMove.
Print Assumptions
  AguaLPendingLqMove.empty
  AguaLPendingLqMove.move.
