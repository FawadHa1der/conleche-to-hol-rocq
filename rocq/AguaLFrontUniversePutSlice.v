(** The original writer's checked append capacity establishes a nonwrapping
    allocated slice; interning may safely retain its offset and length. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaPoolAddress
 AguaLFrontPoolRoom AguaLFrontPoolAppendFrame AguaLFrontStrPutPool AguaLFrontUniversePutModel
 AguaLFrontUniversePutFrame AguaLFrontUniversePutRoom AguaLFrontUniversePutPool.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaPoolAddress
 AguaLFrontPoolRoom AguaLFrontPoolAppendFrame AguaLFrontStrPutPool AguaLFrontUniversePutModel
 AguaLFrontUniversePutFrame AguaLFrontUniversePutRoom AguaLFrontUniversePutPool.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUniversePutSlice.
Local Opaque U W add poolIndex poolTier.
Theorem universe_put_slice_bounded fuel m start offset length final:
 PoolOK m->universePutModel fuel m start=Some([offset;length],final)->U offset+U length=U(poolTop final).
Proof.
 intros OK Model;pose proof(universe_put_model_frame fuel m start[offset;length]final Model)as Frame.
 unfold universePutModel in Model;destruct(_ <? _);[discriminate|].
 destruct(universePutFuel _ _ _ _ _ _ _)as[[count after]|]eqn:Loop;[|discriminate].
 injection Model as Offset Length Final;subst offset length final.
 destruct(universe_put_fuel_pool fuel m(poolTop m)_ _ count after(pool_ok_top _ OK)(pool_ok_small _ OK)(pool_room_initial _ OK)Loop)as[Prefix Top].
 pose proof(universe_put_fuel_room fuel m(poolTop m)_ _ count after(pool_ok_small _ OK)(pool_room_initial _ OK)Loop)as Room.
 pose proof(pool_room_small after(poolTop m)count(pool_small_string_frame _ _ Frame(pool_ok_small _ OK))Room)as Fit.
 rewrite Top,pool_slice_add_unsigned by exact Fit;reflexivity.
Qed.
End AguaLFrontUniversePutSlice.
Print Assumptions AguaLFrontUniversePutSlice.universe_put_slice_bounded.
