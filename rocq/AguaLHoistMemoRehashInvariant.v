(** Hoist specialization of the checked sparse memo proof. Payloads
    range over complete machine words, as required for source positions. *)
(** The upstream rehash invariant with a computable prefix map: only the
    new region changes, stamps remain bounded, and it represents moved keys. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaGrowthFrame AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoAtPointwise AguaLHoistMemoRelation AguaLFrontMemoPrefix AguaLHoistMemoPrefixSteps.
Import X64Words AguaL AguaLArenaGrowthFrame AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoAtPointwise AguaLHoistMemoRelation AguaLFrontMemoPrefix AguaLHoistMemoPrefixSteps.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistMemoRehashInvariant.
Definition HoistMemoRecordEqual schema m old j := memoSlotStamp schema m j=memoSlotStamp schema old j /\
  memoKey1 schema m j=memoKey1 schema old j /\ memoKey2 schema m j=memoKey2 schema old j /\ memoValue schema m j=memoValue schema old j.
Definition HoistMemoRehashInvariant schema old table epoch base newbase newcount cursor m :=
  GrowthFrame (tier0 (memoArray schema)) old m /\
  (forall j,U j<memoSlots schema old -> (U j<U newbase \/ U newbase+U newcount<=U j) -> HoistMemoRecordEqual schema m old j) /\
  (forall j,U j<memoSlots schema old -> U (memoSlotStamp schema m j)<=U epoch) /\
  MemoAt word word schema hoistWordCodec HoistWordValue epoch newbase newcount m
    (memoPrefixMap schema old table epoch base cursor).
Theorem hoist_memo_rehash_initial schema old table newbase newcount :
  MemoRegionOK schema old -> U newbase=U (memoBase schema old)+U (memoCount schema old) ->
  U newbase+U newcount<=memoSlots schema old ->
  HoistMemoRehashInvariant schema old table (memoStamp schema old) (memoBase schema old)
    newbase newcount (memoBase schema old) old.
Proof.
  intros [_ [Stamps [Above Header]]] Base End.
  split;[apply growth_frame_refl|split;[intros;repeat split;reflexivity|split;[exact Stamps|]]].
  apply memo_at_empty;[intro key;apply hoist_memo_prefix_empty|].
  intros j [Lower Upper];apply Above;lia.
Qed.
Print Assumptions hoist_memo_rehash_initial.
End AguaLHoistMemoRehashInvariant.
