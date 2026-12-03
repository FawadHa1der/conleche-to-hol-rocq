(** Actual escaped-string allocation establishes the complete pool-growth
    relation, including tier and saved-frontier facts.  The allocation room
    used below is derived from successful runtime checks, not supplied to
    the invocation theorem.  This is ordinary pool append, not pool_copy0. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaPool
 AguaLArenaPoolAddress AguaLArenaPoolPrefix AguaLCoreGrowth
 AguaLFrontStringWriteFrame AguaLFrontPoolRoom AguaLFrontPoolFinish
 AguaLFrontEscapeLoopCode AguaLFrontEscapeTail AguaLFrontStrPutPool
 AguaLFrontStrPutAllocation.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaPool
 AguaLArenaPoolAddress AguaLArenaPoolPrefix AguaLCoreGrowth
 AguaLFrontStringWriteFrame AguaLFrontPoolRoom AguaLFrontPoolFinish
 AguaLFrontEscapeLoopCode AguaLFrontEscapeTail AguaLFrontStrPutPool
 AguaLFrontStrPutAllocation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontStringCoreGrowth.
Local Opaque word byte U W add sub poolTop poolIndex.

Theorem string_write_core_levels m final :
 StringWriteFrame m final -> CoreLvlCnt m final.
Proof.
 intro Frame;constructor.
 - unfold scratchFlag;apply(string_frame_control m final Frame);discriminate.
 - intros i Inside.
   assert(Nonzero:i<>W 0).
   { intro Zero;subst i;cbn[levelControls In]in Inside.
     repeat destruct Inside as[Equal|Inside];try contradiction;
      apply(f_equal U)in Equal;rewrite !U_W in Equal;
      vm_compute in Equal;discriminate. }
   rewrite(string_frame_control m final Frame i Nonzero);lia.
Qed.

Theorem string_append_core_growth m final count :
 PoolOK m -> StringWriteFrame m final ->
 poolTop final=add(poolTop m)count -> PoolRoom m(poolTop m)count ->
 PoolPrefixAgree m final(poolTop m) -> CorePoolGrew m final.
Proof.
 intros Pool Frame Top Room Prefix.
 pose proof(pool_room_small m(poolTop m)count(pool_ok_small m Pool)Room)as Fit.
 assert(Unsigned:U(poolTop final)=U(poolTop m)+U count).
 { rewrite Top;apply pool_slice_add_unsigned;exact Fit. }
 constructor.
 - rewrite Unsigned;pose proof(U_range count);lia.
 - unfold poolCapacity;rewrite !(string_frame_sizes m final Frame);reflexivity.
 - exact Prefix.
 - exact(string_write_core_levels m final Frame).
 - destruct(Z_lt_ge_dec(U(poolTop m))1099511627776)as[Low|High];[left|right;lia].
   assert(Index:U(poolIndex(poolTop m))=U(poolTop m)).
   { rewrite pool_index_unsigned,Z.mod_small;pose proof(U_range(poolTop m));lia. }
   rewrite Index in Fit;rewrite Unsigned;exact Fit.
 - unfold poolSavedTop,readWord.
   rewrite(string_frame_arrays m final Frame(tier0 62));
    [reflexivity|discriminate|discriminate].
Qed.

Theorem pool_growth_fresh_slice m final count :
 CorePoolGrew m final -> U(poolTop final)=U(poolTop m)+U count ->
 PoolSliceLive final(poolTop m)count.
Proof.
 intros Growth Unsigned;unfold PoolSliceLive;split;[lia|].
 destruct(grew_tier m final Growth)as[Low|High];[left;exact Low|right;left;exact High].
Qed.

Theorem str_put_core_growth p fuel classes name escapeName utf8Name state start ending values final :
 lookup p name=Some(exactStrPutEscape classes escapeName utf8Name) ->
 EscapeReadContract p escapeName -> EscapeWriteContract p utf8Name ->
 PoolOK(heap state) ->
 invoke p(exec p fuel)name[start;ending]state=Ok(values,final) ->
 exists count,values=[poolTop(heap state);count] /\
 StringWriteFrame(heap state)(heap final) /\
 poolTop(heap final)=add(poolTop(heap state))count /\
 U(poolTop(heap final))=U(poolTop(heap state))+U count /\
 CorePoolGrew(heap state)(heap final) /\
 PoolSliceLive(heap final)(poolTop(heap state))count /\ PoolOK(heap final).
Proof.
 intros Lookup Read Write Pool Run.
 destruct(str_put_allocation p fuel classes name escapeName utf8Name state start ending values final
  Lookup Read Write Pool Run)as[count[Values[Frame[Top[Unsigned Room]]]]].
 pose proof(str_put_pool_prefix p fuel classes name escapeName utf8Name state start ending values final
  Lookup Read Write Pool Run)as Prefix.
 pose proof(string_append_core_growth(heap state)(heap final)count Pool Frame Top Room Prefix)as Growth.
 exists count;split;[exact Values|split;[exact Frame|split;[exact Top|split;[exact Unsigned|]]]].
 split;[exact Growth|split].
 - exact(pool_growth_fresh_slice(heap state)(heap final)count Growth Unsigned).
 - exact(pool_ok_append(heap state)(heap final)count Pool Frame Top Room).
Qed.

End AguaLFrontStringCoreGrowth.
Print Assumptions AguaLFrontStringCoreGrowth.string_append_core_growth.
Print Assumptions AguaLFrontStringCoreGrowth.pool_growth_fresh_slice.
Print Assumptions AguaLFrontStringCoreGrowth.str_put_core_growth.
