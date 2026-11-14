(** The exact source UTF-8 output is visible through the actual tagged
    pool reader, rather than only through a selected backing array. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLArenaPool
  AguaLArenaPoolAddress AguaLFrontUtf8Model AguaLFrontUtf8ReadResult
  AguaLFrontUtf8PoolCursor AguaLFrontSourceUtf8Read Scan.
Import X64Words AguaL AguaLArenaHandleBitOps AguaLArenaPool AguaLArenaPoolAddress
  AguaLFrontUtf8Model AguaLFrontUtf8ReadResult AguaLFrontUtf8PoolCursor AguaLFrontSourceUtf8Read.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourcePoolByte.
Local Opaque word byte U W add sub poolIndex poolTier.
Theorem utf8_put_pool_source_byte m top count cp advanced final n :
  U(poolIndex top)+U count+Z.of_nat(List.length(utf8Words cp))<1099511627776 ->
  utf8PutModel m top count cp=Some(advanced,final) -> U cp<1114112 ->
  (n<List.length(utf8Words cp))%nat ->
  U(poolRead final(add top(add count(W(Z.of_nat n)))))=
    Z.of_nat(nth n(Scan.utf8Of(Z.to_nat(U cp)))0%nat).
Proof.
  intros Capacity Run Unicode Within.
  pose proof(pool_index_bound top)as Index;pose proof(U_range count)as Count.
  assert(Offset:U(add count(W(Z.of_nat n)))=U count+Z.of_nat n).
  { rewrite add_unsigned,(word_constant_value(Z.of_nat n))by(unfold wordModulus;lia).
    apply Z.mod_small;unfold wordModulus;lia. }
  rewrite pool_read_resolved by(rewrite Offset;lia).
  apply(utf8_put_source_byte m top count cp advanced final _ n);
    [apply utf8_pool_cursor_fits;exact Capacity|exact Run|exact Unicode|exact Within|].
  rewrite add_unsigned,Offset,(utf8_pool_cursor_offset top count cp Capacity).
  rewrite Z.mod_small by(unfold wordModulus;lia);lia.
Qed.
Print Assumptions utf8_put_pool_source_byte.
End AguaLFrontSourcePoolByte.
