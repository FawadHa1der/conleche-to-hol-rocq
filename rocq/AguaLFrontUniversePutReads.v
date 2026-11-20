(** The physical writer collects exactly the input-only sequence of resolved
    source IDs. The checked allocation proof derives its unwrapped length. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLFrontPoolRoom
 AguaLFrontStringWriteFrame AguaLFrontUniversePutModel AguaLFrontUniversePutFrame
 AguaLFrontUniversePutRoom AguaLFrontUniverseReadModel.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLFrontPoolRoom
 AguaLFrontStringWriteFrame AguaLFrontUniversePutModel AguaLFrontUniversePutFrame
 AguaLFrontUniversePutRoom AguaLFrontUniverseReadModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUniversePutReads.
Local Opaque U W add universeReadNext.
Theorem universe_put_fuel_reads fuel m top cursor count returned final:
 PoolSmall m->PoolRoom m top count->
 universePutFuel fuel m top(poolTier top)(poolIndex top)cursor count=Some(returned,final)->
 exists values,universeReadFuel fuel m cursor=Some values /\U returned=U count+Z.of_nat(List.length values).
Proof.
 revert m cursor count returned final;induction fuel as[|fuel IH];intros m cursor count returned final Small Room Run;[discriminate|].
 cbn[universePutFuel]in Run;rewrite universe_put_read_step in Run;cbn[universeReadFuel].
 destruct(universeReadNext m cursor)as[[|next|next id value]|]eqn:Read;cbn[universePutFromRead]in Run;try discriminate.
 - unfold universePutFinishModel in Run;destruct(bound(W 0)(words m(tier0 1)));[|discriminate].
   injection Run as Count Final;subst returned final;exists[];split;[reflexivity|cbn;lia].
 - destruct(IH m next count returned final Small Room Run)as[values[Reads Count]].
   exists values;auto.
 - destruct(universePutAppendModel m(poolTier top)(poolIndex top)next count value)as[result|]eqn:Append;[|discriminate].
   destruct(universe_put_append_room m top next count value result Small Room Append)as[after[Result[Count Room']]];subst result.
   assert(Frame:StringWriteFrame m after).
   { unfold universePutAppendModel in Append.
     repeat match type of Append with context[if ?b then _ else _]=>destruct b;try discriminate end.
     injection Append as Memory;subst after;apply universe_put_pool_frame. }
   destruct(IH after next(add count(W 1))returned final(pool_small_string_frame _ _ Frame Small)Room' Run)
    as[values[Reads Length]].
   rewrite(universe_read_fuel_frame fuel m after next Frame)in Reads.
   exists((id,value)::values);rewrite Reads;split;[reflexivity|cbn[List.length];rewrite Nat2Z.inj_succ;lia].
Qed.
End AguaLFrontUniversePutReads.
Print Assumptions AguaLFrontUniversePutReads.universe_put_fuel_reads.
