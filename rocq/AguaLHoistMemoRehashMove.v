(** Hoist specialization of the checked sparse memo proof. Payloads
    range over complete machine words, as required for source positions. *)
(** Relocating a live old sparse record preserves the full constructive
    rehash invariant and extends its prefix map by precisely that binding. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaGrowthFrame AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoGrowBounds AguaLArenaMemoRange AguaLArenaMemoSlotFree AguaLArenaMemoMoveMemory
  AguaLArenaMemoMoveObservations AguaLArenaMemoMoveFrame AguaLArenaMemoFreshRegion AguaLArenaMemoAtPointwise
  AguaLArenaMemoRehashModel AguaLFrontTableOverwrite AguaLHoistMemoRelation AguaLHoistSparseReinsert AguaLFrontMemoPrefix
  AguaLHoistMemoPrefixSteps AguaLHoistMemoRehashInvariant AguaLHoistMemoRehashFacts.
Import ListNotations X64Words AguaL AguaLArenaGrowthFrame AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoGrowBounds AguaLArenaMemoRange AguaLArenaMemoSlotFree AguaLArenaMemoMoveMemory
  AguaLArenaMemoMoveObservations AguaLArenaMemoMoveFrame AguaLArenaMemoFreshRegion AguaLArenaMemoAtPointwise
  AguaLArenaMemoRehashModel AguaLFrontTableOverwrite AguaLHoistMemoRelation AguaLHoistSparseReinsert AguaLFrontMemoPrefix
  AguaLHoistMemoPrefixSteps AguaLHoistMemoRehashInvariant AguaLHoistMemoRehashFacts.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistMemoRehashMove.
Local Opaque U W add mul eqb.
Theorem hoist_memo_rehash_move schema old table newbase newcount cursor m slot steps :
  HoistSparseRelation schema old table ->
  U newbase=U (memoBase schema old)+U (memoCount schema old) ->
  MemoRange (memoArray schema) old newbase newcount ->
  U (memoBase schema old)<=U cursor -> U cursor<U newbase ->
  HoistMemoRehashInvariant schema old table (memoStamp schema old) (memoBase schema old) newbase newcount cursor m ->
  memoRehashLive (memoArray schema) m (memoStamp schema old) cursor=true ->
  memoSlotProbe (memoArray schema) m (memoKey1 schema m cursor) (memoKey2 schema m cursor)
    (memoStamp schema old) newbase newcount=[W 0;slot;steps] ->
  HoistMemoRehashInvariant schema old table (memoStamp schema old) (memoBase schema old) newbase newcount
    (add cursor (W 1)) (memoMoveMemory (memoArray schema) m slot (memoStamp schema old)
      (memoKey1 schema m cursor) (memoKey2 schema m cursor) (memoValue schema m cursor)).
Proof.
  intros Relation NewBase Range Lower Before Inv Live Free.
  pose proof (hoist_memo_rehash_old_record schema old table (memoStamp schema old) (memoBase schema old)
    newbase newcount cursor m Range Before Inv) as [OldStamp [OldKey1 [OldKey2 OldValue]]].
  apply hoist_memo_rehash_live_spec in Live;destruct Live as [Live Allowed].
  destruct Relation as [Room [Epoch [Region [Original Rest]]]].
  assert (InsideOld:InRegion (memoBase schema old) (memoCount schema old) cursor) by (unfold InRegion;lia).
  destruct (Original cursor InsideOld ltac:(rewrite <-OldStamp;exact Live) ltac:(rewrite <-OldKey1;exact Allowed))
    as [Valid [value [Found Reading]]].
  change (memoKey1 schema old cursor<>tombstone /\ memoKey2 schema old cursor=W 0) in Valid.
  change (table (memoKey1 schema old cursor)=Some value) in Found.
  destruct Reading as [Value Fits].
  assert (Key2:memoKey2 schema m cursor=W 0) by (rewrite OldKey2;exact (proj2 Valid)).
  assert (CurrentFound:table (memoKey1 schema m cursor)=Some (memoValue schema m cursor)).
  { rewrite OldKey1,OldValue,Value;exact Found. }
  assert (CurrentFits:U (memoValue schema m cursor)<wordModulus) by (rewrite OldValue,Value;exact Fits).
  rewrite Key2 in Free |- *.
  destruct Inv as [Frame [Outside [Stamps At]]].
  pose proof (memo_range_frame (memoArray schema) old m newbase newcount Frame Range) as CurrentRange.
  destruct (memo_slot_free schema m (memoStamp schema old) newbase newcount (memoKey1 schema m cursor) (W 0) slot steps CurrentRange Free)
    as [InSlot OtherFree Path].
  pose proof (memo_range_small (memoArray schema) m newbase newcount slot CurrentRange InSlot) as SlotSmall.
  pose proof (memo_range_record (memoArray schema) m newbase newcount slot CurrentRange InSlot) as Bounds.
  set (final:=memoMoveMemory (memoArray schema) m slot (memoStamp schema old) (memoKey1 schema m cursor) (W 0) (memoValue schema m cursor)).
  destruct (memo_move_here schema m slot (memoStamp schema old) (memoKey1 schema m cursor) (W 0) (memoValue schema m cursor) Bounds)
    as [Here Keys];fold final in Here,Keys.
  assert (Others:forall j,U j<memoSlots schema old -> slot<>j -> HoistMemoRecordEqual schema final m j).
  { intros j Physical Different;apply memo_move_elsewhere;[exact (proj2 SlotSmall)|apply (memo_storage_slot_small schema old);exact Physical|exact Different]. }
  split.
  - eapply growth_frame_trans;[exact Frame|apply memo_move_frame].
  - split.
    + intros j Physical Side;assert (Different:slot<>j) by (intro Equal;subst j;unfold InRegion in InSlot;destruct Side;lia).
      destruct (Others j Physical Different) as [S [K1 [K2 V]]];unfold HoistMemoRecordEqual;rewrite S,K1,K2,V;apply Outside;assumption.
    + split.
      * intros j Physical;destruct (eqb j slot) eqn:Same.
        -- apply eqb_spec in Same;subst j;rewrite Here;lia.
        -- apply eqb_false in Same;rewrite (proj1 (Others j Physical ltac:(congruence)));apply Stamps;exact Physical.
      * eapply memo_at_pointwise with (f:=bindFront (memoPrefixMap schema old table (memoStamp schema old) (memoBase schema old) cursor) (memoKey1 schema m cursor) (memoValue schema m cursor)).
        -- intro key;rewrite OldKey1;symmetry;apply hoist_memo_prefix_live;[pose proof (U_range newbase);lia|exact Lower|
             rewrite <-OldStamp;exact Live|rewrite <-OldKey1;exact Allowed|rewrite <-OldKey1;exact CurrentFound].
        -- exact (hoist_sparse_reinsert schema m (memoStamp schema old) newbase newcount
             (memoPrefixMap schema old table (memoStamp schema old) (memoBase schema old) cursor)
             (memoKey1 schema m cursor) slot steps (memoValue schema m cursor) CurrentRange At Allowed CurrentFits Free).
Qed.
Print Assumptions hoist_memo_rehash_move.
End AguaLHoistMemoRehashMove.
