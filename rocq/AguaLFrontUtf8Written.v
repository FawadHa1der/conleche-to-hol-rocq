(** The checked UTF-8 emitter appends exactly its encoded word sequence
    to the already written physical output, preserving that entire prefix. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaPool AguaLArenaPoolAddress
  AguaLFrontPoolWritten AguaLFrontPoolRoom AguaLFrontUtf8Model AguaLFrontUtf8ReadResult AguaLFrontUtf8PoolCursor.
Import X64Words AguaL AguaLArenaMemory AguaLArenaPool AguaLArenaPoolAddress AguaLFrontPoolWritten
  AguaLFrontPoolRoom AguaLFrontUtf8Model AguaLFrontUtf8ReadResult AguaLFrontUtf8PoolCursor.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUtf8Written.
Local Opaque word byte U W add sub poolTier poolIndex utf8Words utf8PutModel.
Theorem utf8_put_written m top count old cp advanced final :
  U top<2199023255552 -> PoolSmall m -> PoolRoom m top count ->
  U count=Z.of_nat(List.length old) -> PoolWritten m top old ->
  utf8PutModel m top count cp=Some(advanced,final) ->
  U advanced=Z.of_nat(List.length(old++utf8Words cp)) /\
  PoolWritten final top(old++utf8Words cp).
Proof.
  intros Top Small Room Count Written Run.
  destruct(utf8_room_checked m top count cp advanced final Top Small Room Run)as[Advanced[Capacity Next]].
  pose proof(pool_room_cursor m top count cp Top Small Room)as Fits.
  split;[rewrite app_length,Nat2Z.inj_add,<-Count;exact Advanced|].
  apply(pool_written_append m final top old(utf8Words cp));[rewrite <-Count;exact Capacity|exact Written| |].
  - intros x Before;change(tierA 0(poolTier top))with(tierA 0(utf8Tier top)).
    apply(utf8_put_read_frame m top count cp advanced final x Fits Run).
    left;rewrite(utf8_pool_cursor_offset top count cp Capacity),Count;exact Before.
  - intros x Inside;change(tierA 0(poolTier top))with(tierA 0(utf8Tier top)).
    rewrite <-Count;rewrite <-(utf8_pool_cursor_offset top count cp Capacity).
    apply(utf8_put_read_value m top count cp advanced final x Fits Run).
    rewrite(utf8_pool_cursor_offset top count cp Capacity),Count;exact Inside.
Qed.
Print Assumptions utf8_put_written.
End AguaLFrontUtf8Written.
