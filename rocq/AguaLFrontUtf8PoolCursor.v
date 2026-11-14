(** The actual 40-bit pool-index invariant supplies the absolute cursor
    condition used by UTF-8 readback, including the two-tier address split. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaHandleBitOps
  AguaLArenaPool AguaLArenaPoolAddress AguaLFrontUtf8Model AguaLFrontUtf8ReadResult.
Import X64Words X64CompilerBin AguaL AguaLArenaHandleBitOps AguaLArenaPool AguaLArenaPoolAddress
  AguaLFrontUtf8Model AguaLFrontUtf8ReadResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUtf8PoolCursor.
Local Opaque word byte U W add sub poolTier poolIndex.
Theorem utf8_pool_base top : U(utf8Base top)=U top-U(poolIndex top).
Proof.
  unfold utf8Base;change(utf8Tier top)with(poolTier top);unfold evalBin.
  rewrite(word_constant_value 40)by(unfold wordModulus;lia).
  change(40 mod 64)with 40;rewrite Z.shiftl_mul_pow2 by lia.
  rewrite pool_tier_unsigned,U_W;change(2^40)with 1099511627776.
  pose proof(U_range top)as Top;pose proof(pool_index_bound top)as Index.
  pose proof(Z.div_mod (U top)1099511627776 ltac:(lia))as Split.
  rewrite pool_index_unsigned in *.
  rewrite Z.mod_small;lia.
Qed.
Theorem utf8_pool_cursor_fits top count cp :
  U(poolIndex top)+U count+Z.of_nat(List.length(utf8Words cp))<1099511627776 ->
  Utf8CursorFits top count cp.
Proof.
  intro Fits;unfold Utf8CursorFits.
  rewrite pool_slice_add_unsigned by (pose proof(utf8_words_length cp);lia).
  rewrite utf8_pool_base.
  pose proof(U_range top)as Top;pose proof(U_range count)as Count;pose proof(pool_index_bound top)as Index.
  pose proof(Z.div_mod (U top)1099511627776 ltac:(lia))as Split.
  assert(Quotient:U top/1099511627776<16777216).
  { apply Z.div_lt_upper_bound;unfold wordModulus in Top;lia. }
  rewrite <-pool_index_unsigned in Split;unfold wordModulus;lia.
Qed.
Theorem utf8_pool_cursor_offset top count cp :
  U(poolIndex top)+U count+Z.of_nat(List.length(utf8Words cp))<1099511627776 ->
  U(add top count)-U(utf8Base top)=U(poolIndex top)+U count.
Proof.
  intro Fits;rewrite pool_slice_add_unsigned by(pose proof(utf8_words_length cp);lia).
  rewrite utf8_pool_base;lia.
Qed.
Print Assumptions utf8_pool_cursor_fits.
End AguaLFrontUtf8PoolCursor.
