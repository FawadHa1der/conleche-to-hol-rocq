(** Actual str_put_esc preserves every previously allocated pool byte and
    live name slice.  The only pool premise is the pinned upstream PoolOK
    invariant; all reached write bounds come from successful runtime checks. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaPool
  AguaLArenaPoolPrefix AguaLArenaNamePoolBytes AguaLFrontEscapeLoopCode AguaLFrontEscapeTail
  AguaLFrontPoolRoom AguaLFrontCheckedRoom AguaLFrontEscapeCheckedModel
  AguaLFrontStrPutCheckedModel AguaLFrontStrPutCheckedExecution.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaPool AguaLArenaPoolPrefix
  AguaLArenaNamePoolBytes AguaLFrontEscapeLoopCode AguaLFrontEscapeTail AguaLFrontPoolRoom
  AguaLFrontCheckedRoom AguaLFrontEscapeCheckedModel AguaLFrontStrPutCheckedModel AguaLFrontStrPutCheckedExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontStrPutPool.
Local Opaque word byte U W add sub escapeCheckedLoop.
Lemma pool_ok_small m : PoolOK m -> PoolSmall m.
Proof.
  intros [_[Capacity Rest]];unfold poolCapacity in Capacity.
  destruct((Z.of_nat(List.length(words m(tier0 0)))<?1099511627776)&&
    (Z.of_nat(List.length(words m(Tiered 0 true)))<?1099511627776))eqn:Small;
    [|unfold wordModulus in Capacity;lia].
  apply andb_true_iff in Small;destruct Small as[Low High];split;apply Z.ltb_lt;assumption.
Qed.
Lemma pool_ok_top m : PoolOK m -> U(poolTop m)<2199023255552.
Proof.
  intro OK;pose proof(pool_ok_small m OK)as Small;destruct OK as[_[_[Top Rest]]].
  rewrite(pool_capacity_small m Small)in Top;lia.
Qed.
Lemma pool_read_control m value address :
  poolRead(set64 m(tier0 1)(W 0)value)address=poolRead m address.
Proof.
  unfold poolRead;apply read_word_set64_other;intro Same.
  apply(f_equal arr)in Same;discriminate.
Qed.
Theorem str_put_pool_prefix p fuel classes name escapeName utf8Name s start ending values final :
  lookup p name=Some(exactStrPutEscape classes escapeName utf8Name) ->
  EscapeReadContract p escapeName -> EscapeWriteContract p utf8Name -> PoolOK(heap s) ->
  invoke p(exec p fuel)name[start;ending]s=Ok(values,final) ->
  PoolPrefixAgree(heap s)(heap final)(poolTop(heap s)).
Proof.
  intros Lookup Read Write OK Run.
  destruct(str_put_checked_invoke p fuel classes name escapeName utf8Name s start ending values final Lookup Read Write Run)
    as[Locals Model].
  unfold strPutCheckedModel in Model.
  destruct(escapeCheckedLoop fuel(heap s)classes(poolTop(heap s))(poolTier(poolTop(heap s)))
    (poolIndex(poolTop(heap s)))ending start(W 0))as[[count after]|]eqn:Loop;[|discriminate].
  injection Model as Values Memory.
  destruct(escape_checked_loop_room fuel(heap s)classes(poolTop(heap s))ending start(W 0)count after
    (pool_ok_top _ OK)(pool_ok_small _ OK)(pool_room_initial _ OK)Loop)as[Room Prefix].
  intros address Before;rewrite <-Memory,pool_read_control;apply Prefix;exact Before.
Qed.
Theorem str_put_live_name_bytes p fuel classes name escapeName utf8Name s start ending values final offset size :
  lookup p name=Some(exactStrPutEscape classes escapeName utf8Name) ->
  EscapeReadContract p escapeName -> EscapeWriteContract p utf8Name -> PoolOK(heap s) ->
  invoke p(exec p fuel)name[start;ending]s=Ok(values,final) -> PoolSliceLive(heap s)offset size ->
  namePoolBytes(heap final)offset size=namePoolBytes(heap s)offset size.
Proof.
  intros Lookup Read Write OK Run Live;apply name_pool_bytes_live;[|exact Live].
  eapply str_put_pool_prefix;eassumption.
Qed.
Print Assumptions str_put_pool_prefix.
Print Assumptions str_put_live_name_bytes.
End AguaLFrontStrPutPool.
