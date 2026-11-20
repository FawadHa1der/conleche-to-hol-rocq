(** Universe-list hydration preserves the shared name/level state, complete
    decoded level-ID table, and all live name-pool bounds. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaPoolAddress AguaLArenaNamePoolBounded
 AguaLArenaNameLevelState AguaLArenaNameGraphExtension AguaLFrontStringWriteFrame AguaLFrontStringStateFrame
 AguaLFrontStringIdFrame AguaLFrontLevelTable AguaLFrontLevelTableFrame AguaLFrontPoolRoom AguaLFrontPoolAppendFrame AguaLFrontStrPutPool
 AguaLFrontUniversePutModel AguaLFrontUniversePutFrame AguaLFrontUniversePutRoom AguaLFrontUniversePutPool.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaPoolAddress AguaLArenaNamePoolBounded
 AguaLArenaNameLevelState AguaLArenaNameGraphExtension AguaLFrontStringWriteFrame AguaLFrontStringStateFrame
 AguaLFrontStringIdFrame AguaLFrontLevelTable AguaLFrontLevelTableFrame AguaLFrontPoolRoom AguaLFrontPoolAppendFrame AguaLFrontStrPutPool
 AguaLFrontUniversePutModel AguaLFrontUniversePutFrame AguaLFrontUniversePutRoom AguaLFrontUniversePutPool.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUniversePutState.
Local Opaque U W add poolIndex poolTier.
Theorem universe_put_top_monotone fuel m start values final:
 PoolOK m->universePutModel fuel m start=Some(values,final)->U(poolTop m)<=U(poolTop final).
Proof.
 intros OK Model;pose proof(universe_put_model_frame fuel m start values final Model)as Frame.
 unfold universePutModel in Model;destruct(_ <? _);[discriminate|].
 destruct(universePutFuel _ _ _ _ _ _ _)as[[count after]|]eqn:Loop;[|discriminate].
 injection Model as Values Final;subst values final.
 destruct(universe_put_fuel_pool fuel m(poolTop m)_ _ count after(pool_ok_top _ OK)(pool_ok_small _ OK)(pool_room_initial _ OK)Loop)as[Prefix Top].
 pose proof(universe_put_fuel_room fuel m(poolTop m)_ _ count after(pool_ok_small _ OK)(pool_room_initial _ OK)Loop)as Room.
 pose proof(pool_room_small after(poolTop m)count(pool_small_string_frame _ _ Frame(pool_ok_small _ OK))Room)as Fit.
 rewrite Top,pool_slice_add_unsigned by exact Fit;pose proof(U_range count);lia.
Qed.
Theorem universe_put_model_state names levels m final fuel start values handles levelValues:
 PoolOK m->NamePoolBounded m->NameLevelState names levels m->FrontLevelTable levels m handles levelValues->
 universePutModel fuel m start=Some(values,final)->
 NameLevelState names levels final /\NamePoolBounded final /\FrontLevelTable levels final handles levelValues.
Proof.
 intros Pool Bounds State Table Model.
 pose proof(universe_put_model_frame fuel m start values final Model)as Frame.
 destruct(universe_put_model_pool fuel m start values final Pool Model)as[Pool'[Prefix Rest]].
 pose proof(string_shared_state_frame names levels m final Frame Prefix Bounds State)as State'.
 split;[exact State'|split].
 - apply(string_write_pool_bounded m final Frame);[eapply universe_put_top_monotone;eassumption|exact Bounds].
 - apply(front_level_table_names_frame names names levels m final handles levelValues
    (state_names _ _ _ State)(state_names _ _ _ State')(fun _ _ H=>H)(state_levels _ _ _ State')
    (proj2(string_front_tables_frame m final Frame))Table).
Qed.
End AguaLFrontUniversePutState.
Print Assumptions AguaLFrontUniversePutState.universe_put_model_state.
