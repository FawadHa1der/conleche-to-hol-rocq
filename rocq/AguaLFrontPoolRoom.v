(** The physical selected-tier capacity invariant used by the string writer.
    A successful emitter guard establishes the next capacity bound; no
    bound on the entire remaining input span is required. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaSlots AguaLArenaHandleBitOps AguaLArenaPool
  AguaLArenaPoolAddress AguaLArenaGrowthFrame AguaLFrontPoolAppendFrame
  AguaLFrontUtf8Model AguaLFrontUtf8Growth AguaLFrontUtf8ReadResult AguaLFrontUtf8PoolCursor.
Import X64Words X64CompilerBin AguaL AguaLArenaSlots AguaLArenaHandleBitOps AguaLArenaPool AguaLArenaPoolAddress
  AguaLArenaGrowthFrame AguaLFrontPoolAppendFrame AguaLFrontUtf8Model AguaLFrontUtf8Growth
  AguaLFrontUtf8ReadResult AguaLFrontUtf8PoolCursor.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontPoolRoom.
Definition PoolRoom m top count := U(poolIndex top)+U count<=
  Z.of_nat(List.length(words m(tierA 0(poolTier top)))).
Local Opaque word byte U W add sub poolTier poolIndex utf8Words.
Lemma pool_room_small m top count : PoolSmall m -> PoolRoom m top count ->
  U(poolIndex top)+U count<1099511627776.
Proof. intros Small Room;pose proof(pool_small_selected m(poolTier top)Small);unfold PoolRoom in Room;lia. Qed.
Lemma pool_room_initial m : PoolOK m -> PoolRoom m(poolTop m)(W 0).
Proof. intros [_[_[_[_ Room]]]];unfold PoolRoom;rewrite zero_unsigned;lia. Qed.
Theorem pool_room_cursor m top count cp :
  U top<2199023255552 -> PoolSmall m -> PoolRoom m top count -> Utf8CursorFits top count cp.
Proof.
  intros Top Small Room;pose proof(pool_room_small m top count Small Room)as Bound.
  unfold Utf8CursorFits;rewrite pool_slice_add_unsigned by exact Bound;rewrite utf8_pool_base.
  pose proof(pool_index_bound top);pose proof(U_range count);pose proof(utf8_words_length cp).
  unfold wordModulus;lia.
Qed.
Theorem utf8_room_checked m top count cp advanced final :
  U top<2199023255552 -> PoolSmall m -> PoolRoom m top count ->
  utf8PutModel m top count cp=Some(advanced,final) ->
  U advanced=U count+Z.of_nat(List.length(utf8Words cp)) /\
  U(poolIndex top)+U count+Z.of_nat(List.length(utf8Words cp))<1099511627776 /\
  PoolRoom final top advanced.
Proof.
  intros Top Small Room Run.
  destruct(utf8_put_checked_output m top count cp advanced final
    (pool_room_cursor m top count cp Top Small Room)Run)as[Count[Memory Capacity]].
  change(utf8Tier top)with(poolTier top)in Capacity.
  rewrite pool_slice_add_unsigned in Capacity by(apply(pool_room_small m top count Small Room)).
  rewrite utf8_pool_base in Capacity.
  pose proof(pool_small_selected m(poolTier top)Small)as Size.
  pose proof(utf8_words_length cp)as Length;pose proof(pool_index_bound top)as Index.
  assert(Advanced:U advanced=U count+Z.of_nat(List.length(utf8Words cp))).
  { rewrite Count,add_unsigned,(word_constant_value (Z.of_nat(List.length(utf8Words cp))))
      by(unfold wordModulus;lia).
    rewrite Z.mod_small;pose proof(U_range count);unfold wordModulus;lia. }
  split;[exact Advanced|split;[lia|]].
  unfold PoolRoom;rewrite Advanced.
  pose proof(utf8_put_growth m top count cp advanced final Run)as Frame.
  rewrite(growth_sizes _ _ _ Frame);lia.
Qed.
Print Assumptions utf8_room_checked.
End AguaLFrontPoolRoom.
