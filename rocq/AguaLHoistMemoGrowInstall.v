(** Hoist specialization of the checked sparse memo proof. Payloads
    range over complete machine words, as required for source positions. *)
(** Installing the actual region header after rehash restores the complete
    sparse MemoRelation, including epoch/control bounds and all physical stamps. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaGrowthFrame AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoGeometry AguaLArenaMemoFreshObservations AguaLArenaMemoFreshRegion AguaLArenaMemoGrowBounds
  AguaLArenaMemoRange AguaLArenaMemoMoveFrame AguaLArenaMemoGrowModel AguaLArenaMemoGrowMemoryFacts AguaLArenaMemoGrowLayout
  AguaLHoistMemoRelation AguaLHoistMemoRehashInvariant AguaLHoistMemoAtFrame.
Import X64Words AguaL AguaLArenaMemory AguaLArenaGrowthFrame AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoGeometry AguaLArenaMemoFreshObservations AguaLArenaMemoFreshRegion AguaLArenaMemoGrowBounds
  AguaLArenaMemoRange AguaLArenaMemoMoveFrame AguaLArenaMemoGrowModel AguaLArenaMemoGrowMemoryFacts AguaLArenaMemoGrowLayout
  AguaLHoistMemoRelation AguaLHoistMemoRehashInvariant AguaLHoistMemoAtFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistMemoGrowInstall.
Local Opaque U W add mul eqb.
Theorem hoist_memo_grow_install schema old table newbase newcount m live :
  memoArray schema<>1%nat -> HoistSparseRelation schema old table ->
  U newbase=U (memoBase schema old)+U (memoCount schema old) -> MemoRange (memoArray schema) old newbase newcount ->
  GrowthFrame (tier0 (memoArray schema)) old m ->
  (forall j,U j<memoSlots schema old -> (U j<U newbase \/ U newbase+U newcount<=U j) -> HoistMemoRecordEqual schema m old j) ->
  (forall j,U j<memoSlots schema old -> U (memoSlotStamp schema m j)<=U (memoStamp schema old)) ->
  MemoAt word word schema hoistWordCodec HoistWordValue (memoStamp schema old) newbase newcount m table ->
  HoistSparseRelation schema (memoGrowMemory schema m (memoStamp schema old) newbase newcount live) table.
Proof.
  intros Ctl [Room [Epoch [Region OldAt]]] NewBase Range Frame Outside Stamps NewAt.
  pose proof (memo_range_frame (memoArray schema) old m newbase newcount Frame Range) as CurrentRange.
  assert (Stamp:memoStamp schema m=memoStamp schema old).
  { unfold memoStamp,readWord;rewrite (growth_words _ _ _ Frame) by
      (intro Equal;apply (f_equal arr) in Equal;cbn [arr tier0] in Equal;congruence);reflexivity. }
  set (final:=memoGrowMemory schema m (memoStamp schema old) newbase newcount live).
  assert (Layout:memoStamp schema final=memoStamp schema old /\ memoBase schema final=newbase /\
    memoCount schema final=newcount /\ memoSlots schema final=memoSlots schema old).
  { destruct (memo_grow_layout schema m newbase newcount live Ctl CurrentRange) as [E [B [C S]]].
    rewrite Stamp in E,B,C,S;rewrite (memo_frame_slots _ _ _ schema Frame) in S;unfold final;auto. }
  destruct Layout as [EpochFinal [BaseFinal [CountFinal SlotsFinal]]].
  assert (Records:forall j,1<=U j -> U j<memoSlots schema old -> HoistMemoRecordEqual schema final m j).
  { intros j Positive Physical;pose proof (memo_storage_slot_small schema old j Physical) as Small.
    unfold HoistMemoRecordEqual;split.
    - rewrite <-!memo_stamp_address;apply memo_grow_memory_record;try assumption;lia.
    - split.
      + change (readWord final (tier0 (memoArray schema)) (memoAddress j 1)=readWord m (tier0 (memoArray schema)) (memoAddress j 1));apply memo_grow_memory_record;try assumption;lia.
      + split.
        * change (readWord final (tier0 (memoArray schema)) (memoAddress j 2)=readWord m (tier0 (memoArray schema)) (memoAddress j 2));apply memo_grow_memory_record;try assumption;lia.
        * change (readWord final (tier0 (memoArray schema)) (memoAddress j 3)=readWord m (tier0 (memoArray schema)) (memoAddress j 3));apply memo_grow_memory_record;try assumption;lia. }
  assert (Header:readWord final (tier0 (memoArray schema)) (W 0)=memoStamp schema old).
  { unfold final;rewrite memo_grow_memory_header by (try exact Ctl;try lia;apply (memo_range_header_bounds _ _ _ _ CurrentRange));reflexivity. }
  unfold HoistSparseRelation,MemoRelation;split.
  - unfold final;rewrite memo_grow_memory_size,(growth_sizes _ _ _ Frame);exact Room.
  - split;[rewrite EpochFinal;exact Epoch|split].
    + unfold MemoRegionOK;rewrite EpochFinal,BaseFinal,CountFinal,SlotsFinal.
      destruct Range as [Start [Positive End]];split;[right;auto|split].
      * intros j Physical;destruct (eqb j (W 0)) eqn:Zero.
        -- apply eqb_spec in Zero;subst j;unfold memoSlotStamp;change (mul (W 0) (W 4)) with (W 0);rewrite Header;lia.
        -- apply eqb_false in Zero;assert (J:1<=U j).
           { pose proof (U_range j);assert (U j<>0) by (intro E;apply Zero;apply U_injective;rewrite E;reflexivity);lia. }
           rewrite (proj1 (Records j J Physical));apply Stamps;exact Physical.
      * split.
        -- intros j Above Physical;assert (J:1<=U j) by lia.
           rewrite (proj1 (Records j J Physical)),(proj1 (Outside j Physical (or_intror Above))).
           apply (proj1 (proj2 (proj2 Region)));[lia|exact Physical].
        -- rewrite Header;lia.
    + unfold MemoAt;rewrite EpochFinal,BaseFinal,CountFinal;fold (MemoAt word word schema hoistWordCodec HoistWordValue (memoStamp schema old) newbase newcount final table).
      apply (hoist_memo_at_frame schema (memoStamp schema old) newbase newcount m final table CurrentRange);[|exact NewAt].
      intros j [Lower Upper];destruct Range as [Start [Positive End]];apply Records;[lia|unfold memoSlots;lia].
Qed.
Print Assumptions hoist_memo_grow_install.
End AguaLHoistMemoGrowInstall.
