(** The original decimal writer's successful checked allocation is a nonwrapping
    exact slice ending at the final pool frontier. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecordValue AguaLArenaPool AguaLArenaPoolAddress
 AguaLFrontUniversePutRoom AguaLFrontPoolRoom AguaLFrontStrPutPool AguaLFrontNatDecModel AguaLFrontNatDecFrame AguaLFrontNatDecRoom.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecordValue AguaLArenaPool AguaLArenaPoolAddress
 AguaLFrontUniversePutRoom AguaLFrontPoolRoom AguaLFrontStrPutPool AguaLFrontNatDecModel AguaLFrontNatDecFrame AguaLFrontNatDecRoom.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatDecSlice.
Local Opaque U W add poolIndex poolTier.
Theorem nat_dec_slice_bounded fuel m start ending offset length final:
 PoolOK m->natDecModel fuel m start ending=Some([offset;length],final)->U offset+U length=U(poolTop final).
Proof.
 intros OK Model;unfold natDecModel in Model.
 destruct(getZ(words m(tier0 1))(U(W 0)))as[top|]eqn:Read;[|discriminate].
 assert(Top:top=poolTop m)by(unfold poolTop,readWord,getD;rewrite Read;reflexivity);subst top.
 destruct(_<?_);[discriminate|];destruct(natDecLoopModel _ _ _ _ _ _ _ _)as[[count after]|]eqn:Loop;[|discriminate].
 unfold natDecFinishModel in Model;destruct(bound _ _)eqn:Bound;[|discriminate].
 injection Model as Offset Length Final;subst offset length final.
 assert(Frontier:poolTop(set64 after(tier0 1)(W 0)(add(poolTop m)count))=add(poolTop m)count).
 { unfold poolTop;apply read_word_here;exact Bound. }
 pose proof(nat_dec_loop_room _ _ _ _ _ _ _ _ (pool_ok_small _ OK)(pool_room_initial _ OK)Loop)as Room.
 pose proof(nat_dec_loop_frame _ _ _ _ _ _ _ _ _ _ Loop)as Frame.
 pose proof(pool_room_small after(poolTop m)count(pool_small_string_frame _ _ Frame(pool_ok_small _ OK))Room)as Fit.
 rewrite Frontier,pool_slice_add_unsigned by exact Fit;reflexivity.
Qed.
End AguaLFrontNatDecSlice.
Print Assumptions AguaLFrontNatDecSlice.nat_dec_slice_bounded.
