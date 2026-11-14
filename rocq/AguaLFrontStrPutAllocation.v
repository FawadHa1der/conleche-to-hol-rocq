(** A successful checked string append advances the real frontier without
    wrap, so both old live slices and the new slice lie below the new top. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSlots AguaLArenaMemory AguaLArenaWriteRecordValue AguaLArenaPool
  AguaLArenaGrowthFrame AguaLArenaPoolAddress AguaLFrontPoolRoom AguaLFrontCheckedRoom AguaLFrontStrPutPool
  AguaLFrontStringLoopFrame AguaLFrontStringWriteFrame AguaLFrontStrPutModel AguaLFrontEscapeLoopCode
  AguaLFrontEscapeTail AguaLFrontEscapeCheckedModel AguaLFrontStrPutCheckedModel AguaLFrontStrPutCheckedExecution.
Import ListNotations X64Words AguaL AguaLArenaSlots AguaLArenaMemory AguaLArenaWriteRecordValue AguaLArenaPool
  AguaLArenaGrowthFrame AguaLArenaPoolAddress AguaLFrontPoolRoom AguaLFrontCheckedRoom AguaLFrontStrPutPool
  AguaLFrontStringLoopFrame AguaLFrontStringWriteFrame AguaLFrontStrPutModel AguaLFrontEscapeLoopCode
  AguaLFrontEscapeTail AguaLFrontEscapeCheckedModel AguaLFrontStrPutCheckedModel AguaLFrontStrPutCheckedExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontStrPutAllocation.
Local Opaque word byte U W add sub escapeCheckedLoop AguaLFrontEscapeCursor.AguaLFrontEscapeCursor.escapeLoopModel.
Theorem str_put_checked_allocation fuel classes m start ending values final :
  PoolOK m -> strPutCheckedModel fuel classes m start ending=Some(values,final) ->
  exists count,values=[poolTop m;count] /\ StringWriteFrame m final /\
    poolTop final=add(poolTop m)count /\ U(poolTop final)=U(poolTop m)+U count /\
    PoolRoom m(poolTop m)count.
Proof.
  intros OK Model;unfold strPutCheckedModel in Model.
  destruct(escapeCheckedLoop fuel m classes(poolTop m)(poolTier(poolTop m))(poolIndex(poolTop m))ending start(W 0))
    as[[count after]|]eqn:Loop;[|discriminate].
  injection Model as Values Memory;subst values final.
  pose proof(escape_checked_loop_forget _ _ _ _ _ _ _ _ _ _ _ Loop)as Plain.
  pose proof(escape_loop_growth _ _ _ _ _ _ _ _ _ _ Plain)as Frame.
  destruct(escape_checked_loop_room fuel m classes(poolTop m)ending start(W 0)count after
    (pool_ok_top _ OK)(pool_ok_small _ OK)(pool_room_initial _ OK)Loop)as[Room Prefix].
  assert(RoomBefore:PoolRoom m(poolTop m)count).
  { unfold PoolRoom in *;rewrite(growth_sizes _ _ _ Frame)in Room;exact Room. }
  assert(Top:poolTop(set64 after(tier0 1)(W 0)(add(poolTop m)count))=add(poolTop m)count).
  { unfold poolTop at 1;rewrite read_word_here;[reflexivity|].
    unfold bound;rewrite zero_unsigned,(growth_sizes _ _ _ Frame);apply Z.ltb_lt;exact(proj1 OK). }
  exists count;split;[reflexivity|split].
  - apply(str_put_model_frame fuel classes m start ending [poolTop m;count]);unfold strPutEscapeModel;rewrite Plain;reflexivity.
  - split;[exact Top|split;[rewrite Top;apply pool_slice_add_unsigned;exact(pool_room_small m(poolTop m)count(pool_ok_small m OK)RoomBefore)|exact RoomBefore]].
Qed.
Theorem str_put_allocation p fuel classes name escapeName utf8Name s start ending values final :
  lookup p name=Some(exactStrPutEscape classes escapeName utf8Name) ->
  EscapeReadContract p escapeName -> EscapeWriteContract p utf8Name -> PoolOK(heap s) ->
  invoke p(exec p fuel)name[start;ending]s=Ok(values,final) ->
  exists count,values=[poolTop(heap s);count] /\ StringWriteFrame(heap s)(heap final) /\
    poolTop(heap final)=add(poolTop(heap s))count /\ U(poolTop(heap final))=U(poolTop(heap s))+U count /\
    PoolRoom(heap s)(poolTop(heap s))count.
Proof.
  intros Lookup Read Write OK Run;destruct(str_put_checked_invoke p fuel classes name escapeName utf8Name s start ending values final
    Lookup Read Write Run)as[Locals Model];eapply str_put_checked_allocation;eassumption.
Qed.
Print Assumptions str_put_allocation.
End AguaLFrontStrPutAllocation.
