(** The source's checked append guard preserves the physical 40-bit pool
    capacity invariant and rules out count wrapping. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLCapacityWords AguaLBceState AguaLArenaPool AguaLArenaPoolAddress
 AguaLArenaHandleBitOps AguaLFrontPoolRoom AguaLFrontPoolAppendFrame AguaLFrontStringWriteFrame
 AguaLFrontUniversePutModel AguaLFrontUniversePutFrame.
Import ListNotations X64Words AguaL AguaLCapacityWords AguaLBceState AguaLArenaPool AguaLArenaPoolAddress
 AguaLArenaHandleBitOps AguaLFrontPoolRoom AguaLFrontPoolAppendFrame AguaLFrontStringWriteFrame
 AguaLFrontUniversePutModel AguaLFrontUniversePutFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUniversePutRoom.
Local Opaque U W add poolTier poolIndex.
Theorem universe_put_append_room m top cursor count value next:
 PoolSmall m->PoolRoom m top count->
 universePutAppendModel m(poolTier top)(poolIndex top)cursor count value=Some next->
 exists final,next=UniversePutMore cursor(add count(W 1))final /\
 U(add count(W 1))=U count+1 /\PoolRoom final top(add count(W 1)).
Proof.
 intros Small Room Run;pose proof(pool_room_small m top count Small Room)as Fit.
 assert(Index:U(add(poolIndex top)count)=U(poolIndex top)+U count).
 { rewrite add_unsigned,Z.mod_small;pose proof(pool_index_bound top);pose proof(U_range count);unfold wordModulus;lia. }
 unfold universePutAppendModel in Run.
 destruct(U(len64 m(tierA 0(poolTier top)))<=?U(add(poolIndex top)count))eqn:Capacity;[discriminate|].
 destruct(bound(add(poolIndex top)count)(words m(tierA 0(poolTier top))))eqn:Write;[|discriminate].
 injection Run as Next;subst next;apply Z.leb_gt in Capacity;rewrite Index in Capacity.
 pose proof(observed_length_le(tierA 0(poolTier top))m)as Length.
 assert(Count:U(add count(W 1))=U count+1).
 { rewrite add_unsigned;change(U(W 1))with 1;rewrite Z.mod_small;pose proof(pool_index_bound top);pose proof(U_range count);unfold wordModulus;lia. }
 eexists;split;[reflexivity|split;[exact Count|]].
 unfold PoolRoom;rewrite size_set64,Count;lia.
Qed.
Theorem pool_small_string_frame m final:StringWriteFrame m final->PoolSmall m->PoolSmall final.
Proof. intros Frame Small;unfold PoolSmall in *;rewrite !(string_frame_sizes _ _ Frame);exact Small. Qed.
Definition UniversePutRoom top next:=match next with
 |UniversePutDone count after|UniversePutMore _ count after=>PoolRoom after top count end.
Theorem universe_put_next_room m top cursor count next:
 PoolSmall m->PoolRoom m top count->
 universePutNext m top(poolTier top)(poolIndex top)cursor count=Some next->UniversePutRoom top next.
Proof.
 intros Small Room Run.
 unfold universePutNext,universePutNumberModel,universePutFinishModel in Run.
 repeat match type of Run with
 |context[if ?b then _ else _]=>destruct b eqn:?;try discriminate
 |context[match ?o with Some _=>_ |None=>_ end]=>destruct o eqn:?;try discriminate
 end.
 all:try(injection Run as Next;subst next;cbn[UniversePutRoom];unfold PoolRoom;rewrite size_set64;exact Room).
 all:try(injection Run as Next;subst next;exact Room).
 all:destruct(universe_put_append_room m top _ count _ next Small Room Run)as[after[Next[Count After]]];subst next;exact After.
Qed.
Theorem universe_put_fuel_room fuel m top cursor count returned final:
 PoolSmall m->PoolRoom m top count->
 universePutFuel fuel m top(poolTier top)(poolIndex top)cursor count=Some(returned,final)->PoolRoom final top returned.
Proof.
 revert m cursor count returned final;induction fuel as[|fuel IH];intros m cursor count returned final Small Room Run;[discriminate|].
 cbn[universePutFuel]in Run;destruct(universePutNext m top(poolTier top)(poolIndex top)cursor count)as[next|]eqn:Next;[|discriminate].
 pose proof(universe_put_next_room m top cursor count next Small Room Next)as After.
 pose proof(universe_put_next_frame m top(poolTier top)(poolIndex top)cursor count next Next)as Frame.
 destruct next as[done after|cursor' count' after];cbn[UniversePutRoom universePutMemory]in After,Frame.
 - injection Run as Count Final;subst returned final;exact After.
 - eapply IH;[eapply pool_small_string_frame;[exact Frame|exact Small]|exact After|exact Run].
Qed.
End AguaLFrontUniversePutRoom.
Print Assumptions AguaLFrontUniversePutRoom.universe_put_append_room.
Print Assumptions AguaLFrontUniversePutRoom.universe_put_fuel_room.
