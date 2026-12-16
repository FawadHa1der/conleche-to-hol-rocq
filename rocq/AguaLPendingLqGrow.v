(** Installing a grown table writes its control word and three header
    words. Every positive row in the new region still has a concrete
    source comparison with exactly its two keys. Both region geometry
    and the global stamp ceiling are preserved for the next operation. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory
  AguaLArenaGrowthFrame AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoGeometry AguaLArenaMemoFreshObservations AguaLArenaMemoFreshRegion
  AguaLArenaMemoGrowBounds AguaLArenaMemoRange AguaLArenaMemoMoveFrame
  AguaLArenaMemoGrowModel AguaLArenaMemoRehashModel AguaLArenaMemoGrowMemoryFacts
  AguaLArenaMemoGrowLayout AguaLFrontMemoRehashInvariant
  AguaLPendingLevelMemo AguaLPendingLqSlots AguaLPendingLqMove AguaLPendingLqRehash.
Import X64Words X64CompilerBin AguaL AguaLArenaMemory
  AguaLArenaGrowthFrame AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoGeometry AguaLArenaMemoFreshObservations AguaLArenaMemoFreshRegion
  AguaLArenaMemoGrowBounds AguaLArenaMemoRange AguaLArenaMemoMoveFrame
  AguaLArenaMemoGrowModel AguaLArenaMemoRehashModel AguaLArenaMemoGrowMemoryFacts
  AguaLArenaMemoGrowLayout AguaLFrontMemoRehashInvariant
  AguaLPendingLevelMemo AguaLPendingLqSlots AguaLPendingLqMove AguaLPendingLqRehash.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingLqGrow.

Local Opaque U W add mul eqb evalBin memoRehash memoGrowMemory.

Lemma install old names levels z base count m live :
  MemoRegionOK schema old ->
  U base = U (memoBase schema old) + U (memoCount schema old) ->
  MemoRange (memoArray schema) old base count ->
  Moving old names levels z base count m ->
  let final := memoGrowMemory schema m (memoStamp schema old) base count live in
  Valid final names levels z /\ memoStamp schema final = memoStamp schema old /\
  memoBase schema final = base /\ memoCount schema final = count.
Proof.
  intros Region Base Range (Frame & Outside & Stamps & AtNew) final.
  assert (Ctl : memoArray schema <> 1%nat) by discriminate.
  pose proof (memo_range_frame _ _ _ _ _ Frame Range) as CurrentRange.
  assert (Stamp : memoStamp schema m = memoStamp schema old).
  { unfold memoStamp,readWord. rewrite (growth_words _ _ _ Frame) by discriminate. reflexivity. }
  assert (Layout : memoStamp schema final = memoStamp schema old /\
    memoBase schema final = base /\ memoCount schema final = count /\
    memoSlots schema final = memoSlots schema old).
  { destruct (memo_grow_layout schema m base count live Ctl CurrentRange) as (E & B & C & S).
    rewrite Stamp in E,B,C,S. rewrite (memo_frame_slots _ _ _ schema Frame) in S.
    unfold final. exact (conj E (conj B (conj C S))). }
  destruct Layout as (Epoch & BaseFinal & CountFinal & Slots).
  assert (Records : forall j, 1 <= U j -> U j < memoSlots schema old ->
      MemoRecordEqual schema final m j).
  { intros j Positive Physical.
    pose proof (memo_storage_slot_small schema old j Physical) as Small.
    unfold MemoRecordEqual. split.
    - rewrite <- !memo_stamp_address. apply memo_grow_memory_record; try assumption; lia.
    - split.
      + change (readWord final (tier0 (memoArray schema)) (memoAddress j 1) =
          readWord m (tier0 (memoArray schema)) (memoAddress j 1)).
        apply memo_grow_memory_record; try assumption; lia.
      + split.
        * change (readWord final (tier0 (memoArray schema)) (memoAddress j 2) =
            readWord m (tier0 (memoArray schema)) (memoAddress j 2)).
          apply memo_grow_memory_record; try assumption; lia.
        * change (readWord final (tier0 (memoArray schema)) (memoAddress j 3) =
            readWord m (tier0 (memoArray schema)) (memoAddress j 3)).
          apply memo_grow_memory_record; try assumption; lia. }
  assert (Header : readWord final (tier0 (memoArray schema)) (W 0) = memoStamp schema old).
  { unfold final. rewrite memo_grow_memory_header by
      (try exact Ctl; try lia; apply (memo_range_header_bounds _ _ _ _ CurrentRange)).
    reflexivity. }
  split; [|exact (conj Epoch (conj BaseFinal CountFinal))].
  destruct Range as (Start & Positive & End).
  assert (Bound : U base + U count <= memoSlots schema old) by exact End.
  split.
  - unfold MemoRegionOK. rewrite Epoch,BaseFinal,CountFinal,Slots.
    split; [right; exact (conj Start Bound)|]. split.
    + intros j Physical. destruct (eqb j (W 0)) eqn:Zero.
      * apply eqb_spec in Zero. subst j. unfold memoSlotStamp.
        change (mul (W 0) (W 4)) with (W 0). rewrite Header. lia.
      * apply eqb_false in Zero.
        assert (J : 1 <= U j).
        { pose proof (U_range j). assert (U j <> 0).
          { intro E. apply Zero. apply U_injective. rewrite E. reflexivity. } lia. }
        rewrite (proj1 (Records j J Physical)). exact (Stamps j Physical).
    + split.
      * intros j Above Physical.
        rewrite (proj1 (Records j ltac:(lia) Physical)),
          (proj1 (Outside j Physical (or_intror Above))).
        apply (proj1 (proj2 (proj2 Region))); [lia|exact Physical].
      * rewrite Header. lia.
  - rewrite Epoch,BaseFinal,CountFinal. intros j Inside Live.
    destruct Inside as [Lo Hi].
    destruct (Records j ltac:(lia) ltac:(lia)) as (S & K1 & K2 & V).
    rewrite S in Live. rewrite K1,K2,V. exact (AtNew _ (conj Lo Hi) Live).
Qed.

Theorem grown old names levels z final moved :
  Valid old names levels z ->
  memoGrowAt schema (memoStamp schema old) (memoBase schema old)
    (memoCount schema old) old = Some (final,moved) ->
  Valid final names levels z /\ memoStamp schema final = memoStamp schema old /\
  memoBase schema final = add (memoBase schema old) (memoCount schema old) /\
  memoCount schema final = mul (memoCount schema old) (W 2).
Proof.
  intros Good Run. unfold memoGrowAt in Run.
  destruct (eqb (mul (memoCount schema old) (W 2)) (W 0)) eqn:Nonzero; [discriminate|].
  destruct (U (evalBin BShr (len64 old (tier0 (memoArray schema))) (W 2)) <?
    U (add (add (memoBase schema old) (memoCount schema old))
      (mul (memoCount schema old) (W 2)))) eqn:Capacity; [discriminate|].
  destruct (memoRehash (memoArray schema) (memoStamp schema old)
    (add (memoBase schema old) (memoCount schema old)) (mul (memoCount schema old) (W 2))
    (memoBase schema old) (W 0) old) as [[middle live]|] eqn:Rehash; [|discriminate].
  injection Run as Memory Count. subst final moved.
  destruct (memo_grow_bounds schema old (proj1 Good) Nonzero Capacity) as (Base & _ & Range).
  exact (install old names levels z _ _ middle live (proj1 Good) Base Range
    (rehash _ _ _ _ _ _ _ _ Good Base Range Rehash)).
Qed.
End AguaLPendingLqGrow.
Print Assumptions
  AguaLPendingLqGrow.install
  AguaLPendingLqGrow.grown.
