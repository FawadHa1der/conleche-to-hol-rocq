(** The original universe-list writer preserves all previously allocated
    pool slices and the complete PoolOK invariant, not merely array sizes. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecordValue AguaLArenaGrowthFrame
 AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPoolPrefix AguaLFrontPoolPrefixFrame AguaLFrontPoolAppendFrame
 AguaLFrontPoolRoom AguaLFrontPoolFinish AguaLFrontStrPutPool AguaLFrontStringWriteFrame
 AguaLFrontUniversePutModel AguaLFrontUniversePutFrame AguaLFrontUniversePutRoom.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecordValue AguaLArenaGrowthFrame
 AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPoolPrefix AguaLFrontPoolPrefixFrame AguaLFrontPoolAppendFrame
 AguaLFrontPoolRoom AguaLFrontPoolFinish AguaLFrontStrPutPool AguaLFrontStringWriteFrame
 AguaLFrontUniversePutModel AguaLFrontUniversePutFrame AguaLFrontUniversePutRoom.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUniversePutPool.
Local Opaque U W add poolTier poolIndex poolRead.
Theorem universe_put_cell_prefix m top count value:
 U top<2199023255552->PoolSmall m->PoolRoom m top count->
 PoolPrefixAgree m(set64 m(tierA 0(poolTier top))(add(poolIndex top)count)value)top.
Proof.
 intros Top Small Room;apply pool_prefix_from_tier;[exact Top|apply growth_frame_store|].
 intros x Before;apply read_word_set64_index;intro Same;apply(f_equal U)in Same.
 pose proof(pool_room_small m top count Small Room)as Fit.
 rewrite add_unsigned,Z.mod_small in Same;pose proof(pool_index_bound top);pose proof(U_range count);unfold wordModulus;lia.
Qed.
Theorem universe_put_next_prefix m top cursor count next:
 U top<2199023255552->PoolSmall m->PoolRoom m top count->
 universePutNext m top(poolTier top)(poolIndex top)cursor count=Some next->PoolPrefixAgree m(universePutMemory next)top.
Proof.
 intros Top Small Room Run;unfold universePutNext,universePutNumberModel,universePutAppendModel,universePutFinishModel in Run.
 repeat match type of Run with
 |context[if ?b then _ else _]=>destruct b eqn:?;try discriminate
 |context[match ?o with Some _=>_ |None=>_ end]=>destruct o eqn:?;try discriminate
 end;injection Run as Next;subst next;cbn[universePutMemory].
 all:try(apply universe_put_cell_prefix;assumption).
 all:try apply pool_prefix_reflexive.
 all:intros address Before;apply pool_read_control.
Qed.
Theorem universe_put_next_frontier m top tier index cursor count returned after:
 universePutNext m top tier index cursor count=Some(UniversePutDone returned after)->poolTop after=add top returned.
Proof.
 unfold universePutNext,universePutNumberModel,universePutAppendModel,universePutFinishModel.
 repeat match goal with
 | |-context[if ?b then _ else _]=>destruct b eqn:?
 | |-context[match ?o with Some _=>_ |None=>_ end]=>destruct o eqn:?
 end;try discriminate;intro Run;injection Run as Count Memory;subst returned after;unfold poolTop;apply read_word_here;assumption.
Qed.
Theorem universe_put_fuel_pool fuel m top cursor count returned final:
 U top<2199023255552->PoolSmall m->PoolRoom m top count->
 universePutFuel fuel m top(poolTier top)(poolIndex top)cursor count=Some(returned,final)->
 PoolPrefixAgree m final top /\poolTop final=add top returned.
Proof.
 revert m cursor count returned final;induction fuel as[|fuel IH];intros m cursor count returned final Top Small Room Run;[discriminate|].
 cbn[universePutFuel]in Run;destruct(universePutNext m top(poolTier top)(poolIndex top)cursor count)as[next|]eqn:Next;[|discriminate].
 pose proof(universe_put_next_prefix m top cursor count next Top Small Room Next)as Prefix.
 destruct next as[done after|cursor' count' after];cbn[universePutMemory]in Prefix.
 - injection Run as Count Final;subst returned final;split;[exact Prefix|eapply universe_put_next_frontier;exact Next].
 - pose proof(universe_put_next_room m top cursor count _ Small Room Next)as Room'.
   pose proof(universe_put_next_frame m top(poolTier top)(poolIndex top)cursor count _ Next)as Frame.
   destruct(IH after cursor' count' returned final Top(pool_small_string_frame _ _ Frame Small)Room' Run)as[Prefix' Frontier].
   split;[eapply pool_prefix_transitive;eassumption|exact Frontier].
Qed.
Theorem universe_put_model_pool fuel m start values final:
 PoolOK m->universePutModel fuel m start=Some(values,final)->
 PoolOK final /\PoolPrefixAgree m final(poolTop m) /\exists count,values=[poolTop m;count] /\poolTop final=add(poolTop m)count.
Proof.
 intros OK Model;pose proof(universe_put_model_frame fuel m start values final Model)as Frame.
 unfold universePutModel in Model;destruct(_ <? _);[discriminate|].
 destruct(universePutFuel _ _ _ _ _ _ _)as[[count after]|]eqn:Loop;[|discriminate].
 injection Model as Values Final;subst values final.
 destruct(universe_put_fuel_pool fuel m(poolTop m)_ _ count after(pool_ok_top _ OK)(pool_ok_small _ OK)(pool_room_initial _ OK)Loop)
  as[Prefix Frontier].
 split;[|split;[exact Prefix|exists count;auto]].
 apply(pool_ok_append m after count OK Frame Frontier).
 pose proof(universe_put_fuel_room fuel m(poolTop m)_ _ count after(pool_ok_small _ OK)(pool_room_initial _ OK)Loop)as Room.
 unfold PoolRoom in *;rewrite(string_frame_sizes _ _ Frame)in Room;exact Room.
Qed.
End AguaLFrontUniversePutPool.
Print Assumptions AguaLFrontUniversePutPool.universe_put_model_pool.
