(** Hoist specialization of the checked sparse memo proof. Payloads
    range over complete machine words, as required for source positions. *)
(** At the end of the actual finite rehash, the new region represents the
    entire original sparse table, while all storage outside it is unchanged. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaGrowthFrame AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoGrowBounds AguaLArenaMemoAtPointwise AguaLArenaMemoRehashModel
  AguaLHoistMemoRelation AguaLHoistMemoPrefixSteps AguaLHoistMemoRehashInvariant AguaLHoistMemoRehashPreserve.
Import X64Words AguaL AguaLArenaGrowthFrame AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoGrowBounds AguaLArenaMemoAtPointwise AguaLArenaMemoRehashModel
  AguaLHoistMemoRelation AguaLHoistMemoPrefixSteps AguaLHoistMemoRehashInvariant AguaLHoistMemoRehashPreserve.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistMemoRehashed.
Theorem hoist_memo_rehashed schema old table newbase newcount final moved :
  HoistSparseRelation schema old table -> 0<U (memoCount schema old) ->
  U newbase=U (memoBase schema old)+U (memoCount schema old) -> MemoRange (memoArray schema) old newbase newcount ->
  memoRehash (memoArray schema) (memoStamp schema old) newbase newcount (memoBase schema old) (W 0) old=Some(final,moved) ->
  GrowthFrame (tier0 (memoArray schema)) old final /\
  (forall j,U j<memoSlots schema old -> (U j<U newbase \/ U newbase+U newcount<=U j) -> HoistMemoRecordEqual schema final old j) /\
  (forall j,U j<memoSlots schema old -> U (memoSlotStamp schema final j)<=U (memoStamp schema old)) /\
  MemoAt word word schema hoistWordCodec HoistWordValue (memoStamp schema old) newbase newcount final table.
Proof.
  intros Relation Positive Base Range Run;pose proof Relation as [Room [Epoch [Region At]]].
  assert (OldRange:MemoRange (memoArray schema) old (memoBase schema old) (memoCount schema old)).
  { destruct Region as [[Zero|[Start End]] Rest];[lia|unfold MemoRange;auto]. }
  assert (Initial:HoistMemoRehashInvariant schema old table (memoStamp schema old) (memoBase schema old)
    newbase newcount (memoBase schema old) old).
  { apply hoist_memo_rehash_initial;[exact Region|exact Base|exact (proj2 (proj2 Range))]. }
  pose proof (hoist_memo_rehash_preserve schema old table newbase newcount Relation Base Range
    (Z.to_nat (U newbase-U (memoBase schema old))) (memoBase schema old) (W 0) old final moved eq_refl
    ltac:(lia) ltac:(lia) Initial Run) as [Frame [Outside [Stamps NewAt]]].
  split;[exact Frame|split;[exact Outside|split;[exact Stamps|]]].
  eapply memo_at_pointwise;[apply (hoist_memo_prefix_full schema old table (memoStamp schema old) (memoBase schema old) (memoCount schema old) newbase);[exact OldRange|exact Base|exact At]|exact NewAt].
Qed.
Print Assumptions hoist_memo_rehashed.
End AguaLHoistMemoRehashed.
