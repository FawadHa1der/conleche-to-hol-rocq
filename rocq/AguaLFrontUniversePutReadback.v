(** Complete physical output readback for original ls_put. The returned
    pool slice is exactly the sequence of handles resolved from source IDs. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaPoolReadback
 AguaLFrontPoolRoom AguaLFrontStrPutPool AguaLFrontStringWriteFrame
 AguaLFrontUniversePutModel AguaLFrontUniversePutFrame AguaLFrontUniversePutRoom
 AguaLFrontUniverseReadModel AguaLFrontUniversePutValues.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaPoolReadback
 AguaLFrontPoolRoom AguaLFrontStrPutPool AguaLFrontStringWriteFrame
 AguaLFrontUniversePutModel AguaLFrontUniversePutFrame AguaLFrontUniversePutRoom
 AguaLFrontUniverseReadModel AguaLFrontUniversePutValues.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUniversePutReadback.
Local Opaque U W add universeReadNext.
Theorem universe_put_fuel_values fuel m top cursor count returned final acc:
 PoolSmall m->PoolRoom m top count->U count=Z.of_nat(List.length acc)->PoolValues m top acc->
 universePutFuel fuel m top(poolTier top)(poolIndex top)cursor count=Some(returned,final)->
 exists values,universeReadFuel fuel m cursor=Some values /\
 U returned=Z.of_nat(List.length(acc++map snd values)) /\PoolValues final top(acc++map snd values).
Proof.
 revert m cursor count returned final acc;induction fuel as[|fuel IH];intros m cursor count returned final acc Small Room Count Values Run;[discriminate|].
 cbn[universePutFuel]in Run;rewrite universe_put_read_step in Run;cbn[universeReadFuel].
 destruct(universeReadNext m cursor)as[[|next|next id value]|]eqn:Read;cbn[universePutFromRead]in Run;try discriminate.
 - unfold universePutFinishModel in Run;destruct(bound(W 0)(words m(tier0 1)));[|discriminate].
   injection Run as Returned Final;subst returned final;exists[];cbn[map];rewrite app_nil_r;split;[reflexivity|split;[exact Count|]].
   intros n Inside;rewrite pool_read_control;apply Values;exact Inside.
 - exact(IH m next count returned final acc Small Room Count Values Run).
 - destruct(universePutAppendModel m(poolTier top)(poolIndex top)next count value)as[result|]eqn:Append;[|discriminate].
   destruct(universe_put_append_room m top next count value result Small Room Append)as[after[Result[Advanced Room']]];subst result.
   destruct(universe_put_append_values m top next count value _ acc Small Room Count Values Append)as[observed[Same Output]].
   injection Same as Same;subst observed.
   assert(Frame:StringWriteFrame m after).
   { unfold universePutAppendModel in Append.
     repeat match type of Append with context[if ?b then _ else _]=>destruct b;try discriminate end.
     injection Append as Memory;subst after;apply universe_put_pool_frame. }
   assert(Count':U(add count(W 1))=Z.of_nat(List.length(acc++[value]))).
   { rewrite Advanced,Count,length_app,Nat2Z.inj_add;reflexivity. }
   destruct(IH after next(add count(W 1))returned final(acc++[value])
    (pool_small_string_frame _ _ Frame Small)Room' Count' Output Run)as[values[Reads[Length Contents]]].
   rewrite(universe_read_fuel_frame fuel m after next Frame)in Reads.
   exists((id,value)::values);rewrite Reads;split;[reflexivity|].
   cbn[map snd];rewrite <-app_assoc in Length,Contents;exact(conj Length Contents).
Qed.
Theorem universe_put_model_readback fuel m start values final:
 PoolOK m->universePutModel fuel m start=Some(values,final)->
 exists entries count,values=[poolTop m;count] /\
 universeReadFuel fuel m(add start(W 1))=Some entries /\U count=Z.of_nat(List.length entries) /\
 poolWords final(poolTop m)count=map snd entries.
Proof.
 intros OK Run;unfold universePutModel in Run;destruct(_ <? _);[discriminate|].
 destruct(universePutFuel _ _ _ _ _ _ _)as[[count after]|]eqn:Loop;[|discriminate].
 injection Run as Values Final;subst values final.
 destruct(universe_put_fuel_values fuel m(poolTop m)(add start(W 1))(W 0)count after[]
  (pool_ok_small _ OK)(pool_room_initial _ OK)eq_refl ltac:(intros n Bad;cbn in Bad;lia)Loop)
  as[entries[Read[Length Contents]]].
 cbn[app]in Length,Contents;exists entries,count;split;[reflexivity|split;[exact Read|split]].
 - rewrite length_map in Length;exact Length.
 - apply pool_values_words;assumption.
Qed.
End AguaLFrontUniversePutReadback.
Print Assumptions AguaLFrontUniversePutReadback.universe_put_model_readback.
