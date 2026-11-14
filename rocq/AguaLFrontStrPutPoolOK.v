(** Every successful actual escaped-string writer preserves the complete
    physical pool invariant.  This closes the capacity/old-slice boundary
    for repeated string allocations from an initialized pool. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSlots AguaLArenaMemory AguaLArenaWriteRecordValue AguaLArenaPool AguaLArenaGrowthFrame
  AguaLFrontPoolRoom AguaLFrontCheckedRoom AguaLFrontStrPutPool AguaLFrontPoolFinish
  AguaLFrontStringLoopFrame AguaLFrontStringWriteFrame AguaLFrontStrPutModel
  AguaLFrontEscapeLoopCode AguaLFrontEscapeTail AguaLFrontEscapeCheckedModel
  AguaLFrontStrPutCheckedModel AguaLFrontStrPutCheckedExecution.
Import ListNotations X64Words AguaL AguaLArenaSlots AguaLArenaMemory AguaLArenaWriteRecordValue AguaLArenaPool AguaLArenaGrowthFrame
  AguaLFrontPoolRoom AguaLFrontCheckedRoom AguaLFrontStrPutPool AguaLFrontPoolFinish
  AguaLFrontStringLoopFrame AguaLFrontStringWriteFrame AguaLFrontStrPutModel
  AguaLFrontEscapeLoopCode AguaLFrontEscapeTail AguaLFrontEscapeCheckedModel
  AguaLFrontStrPutCheckedModel AguaLFrontStrPutCheckedExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontStrPutPoolOK.
Local Opaque word byte U W add sub escapeCheckedLoop AguaLFrontEscapeCursor.AguaLFrontEscapeCursor.escapeLoopModel.
Theorem str_put_checked_pool_ok fuel classes m start ending values final :
  PoolOK m -> strPutCheckedModel fuel classes m start ending=Some(values,final) -> PoolOK final.
Proof.
  intros OK Model;unfold strPutCheckedModel in Model.
  destruct(escapeCheckedLoop fuel m classes(poolTop m)(poolTier(poolTop m))(poolIndex(poolTop m))ending start(W 0))
    as[[count after]|]eqn:Loop;[|discriminate].
  injection Model as Values Memory;subst values final.
  pose proof(escape_checked_loop_forget _ _ _ _ _ _ _ _ _ _ _ Loop)as Plain.
  pose proof(escape_loop_growth _ _ _ _ _ _ _ _ _ _ Plain)as Frame.
  destruct(escape_checked_loop_room fuel m classes(poolTop m)ending start(W 0)count after
    (pool_ok_top _ OK)(pool_ok_small _ OK)(pool_room_initial _ OK)Loop)as[Room Prefix].
  apply(pool_ok_append m _ count OK).
  - apply(str_put_model_frame fuel classes m start ending [poolTop m;count]).
    unfold strPutEscapeModel;rewrite Plain;reflexivity.
  - unfold poolTop at 1;rewrite read_word_here;[reflexivity|].
    unfold bound;rewrite zero_unsigned,(growth_sizes _ _ _ Frame);apply Z.ltb_lt;exact(proj1 OK).
  - unfold PoolRoom in *;rewrite(growth_sizes _ _ _ Frame)in Room;exact Room.
Qed.
Theorem str_put_pool_ok p fuel classes name escapeName utf8Name s start ending values final :
  lookup p name=Some(exactStrPutEscape classes escapeName utf8Name) ->
  EscapeReadContract p escapeName -> EscapeWriteContract p utf8Name -> PoolOK(heap s) ->
  invoke p(exec p fuel)name[start;ending]s=Ok(values,final) -> PoolOK(heap final).
Proof.
  intros Lookup Read Write OK Run.
  destruct(str_put_checked_invoke p fuel classes name escapeName utf8Name s start ending values final Lookup Read Write Run)
    as[Locals Model].
  eapply str_put_checked_pool_ok;eassumption.
Qed.
Print Assumptions str_put_pool_ok.
End AguaLFrontStrPutPoolOK.
