(** Advancing CTL[0] after a checked append preserves the complete pinned
    PoolOK invariant, including scratch-tier saved-frontier bookkeeping. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaPool AguaLArenaPoolAddress
  AguaLFrontPoolRoom AguaLFrontPoolAppendFrame AguaLFrontStrPutPool AguaLFrontStringWriteFrame.
Import X64Words AguaL AguaLArenaMemory AguaLArenaPool AguaLArenaPoolAddress AguaLFrontPoolRoom
  AguaLFrontPoolAppendFrame AguaLFrontStrPutPool AguaLFrontStringWriteFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontPoolFinish.
Local Opaque word byte U W add sub poolTop poolIndex poolTier.
Theorem pool_ok_append m final count : PoolOK m -> StringWriteFrame m final ->
  poolTop final=add(poolTop m)count -> PoolRoom m(poolTop m)count -> PoolOK final.
Proof.
  intros OK Frame Top Room;pose proof(pool_ok_small m OK)as Small;pose proof(pool_ok_top m OK)as OldTop.
  pose proof(pool_room_small m(poolTop m)count Small Room)as Capacity.
  assert(Unsigned:U(add(poolTop m)count)=U(poolTop m)+U count)by(apply pool_slice_add_unsigned;exact Capacity).
  assert(NewIndex:U(poolIndex(add(poolTop m)count))=U(poolIndex(poolTop m))+U count).
  { rewrite pool_slice_index by exact Capacity;rewrite add_unsigned,Z.mod_small;
      pose proof(pool_index_bound(poolTop m));pose proof(U_range count);unfold wordModulus;lia. }
  assert(NewTop:U(add(poolTop m)count)<2199023255552).
  { pose proof(Z.div_mod(U(poolTop m))1099511627776 ltac:(lia))as Split.
    rewrite <-pool_index_unsigned in Split.
    assert(Quotient:U(poolTop m)/1099511627776<2)by(apply Z.div_lt_upper_bound;lia).
    rewrite Unsigned;lia. }
  assert(Saved:poolSavedTop final=poolSavedTop m).
  { unfold poolSavedTop,readWord;rewrite(string_frame_arrays _ _ Frame (tier0 62));[reflexivity|discriminate|discriminate]. }
  destruct OK as[Ctl[Cap[Bound[SavedBound Initial]]]].
  unfold PoolOK;rewrite Top;rewrite !(string_frame_sizes _ _ Frame).
  assert(CapacitySame:poolCapacity final=poolCapacity m).
  { unfold poolCapacity;rewrite !(string_frame_sizes _ _ Frame);reflexivity. }
  rewrite CapacitySame,(pool_capacity_small m Small),Saved,NewIndex.
  rewrite pool_slice_tier by exact Capacity.
  split;[exact Ctl|split;[lia|split;[lia|split;[|exact Room]]]].
  destruct SavedBound as[Low|High];[left|right;exact High].
  assert(Index:U(poolIndex(poolTop m))=U(poolTop m)).
  { rewrite pool_index_unsigned,Z.mod_small;pose proof(U_range(poolTop m));lia. }
  rewrite Unsigned;rewrite Index in Capacity;exact Capacity.
Qed.
Print Assumptions pool_ok_append.
End AguaLFrontPoolFinish.
