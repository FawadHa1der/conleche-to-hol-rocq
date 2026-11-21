(** Complete physical output readback for original lp_put. The returned
    parameter slice is exactly the sequence of handles resolved from source IDs. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontIdGet
 AguaLFrontParamPutModel AguaLFrontParamPutFrame AguaLFrontParamPutRoom
 AguaLFrontParamReadModel AguaLFrontParamPutValues.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontIdGet
 AguaLFrontParamPutModel AguaLFrontParamPutFrame AguaLFrontParamPutRoom
 AguaLFrontParamReadModel AguaLFrontParamPutValues.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontParamPutReadback.
Local Opaque U W add paramReadNext.
Theorem param_put_fuel_values fuel m top cursor count returned final acc:
 ParamSmall m->ParamRoom m top count->U count=Z.of_nat(List.length acc)->ParamValues m top acc->
 paramPutFuel fuel m top cursor count=Some(returned,final)->
 exists values,paramReadFuel fuel m cursor=Some values /\
 U returned=Z.of_nat(List.length(acc++map snd values)) /\ParamValues final top(acc++map snd values).
Proof.
 revert m cursor count returned final acc;induction fuel as[|fuel IH];intros m cursor count returned final acc Small Room Count Values Run;[discriminate|].
 cbn[paramPutFuel]in Run;rewrite param_put_read_step in Run;cbn[paramReadFuel].
 destruct(paramReadNext m cursor)as[[|next|next id value]|]eqn:Read;cbn[paramPutFromRead]in Run;try discriminate.
 - unfold paramPutFinishModel in Run;destruct(bound(W 0)(words m(tier0 68)));[|discriminate].
   injection Run as Returned Final;subst returned final;exists[];cbn[map];rewrite app_nil_r;split;[reflexivity|split;[exact Count|]].
   apply param_values_header with(count:=count);assumption.
 - exact(IH m next count returned final acc Small Room Count Values Run).
 - destruct(paramPutAppendModel m top next count value)as[result|]eqn:Append;[|discriminate].
   destruct(param_put_append_room m top next count value result Small Room Append)as[after[Result[Advanced Room']]];subst result.
   destruct(param_put_append_values m top next count value _ acc Small Room Count Values Append)as[observed[Same Output]].
   injection Same as Same;subst observed.
   assert(Frame:ParamWriteFrame m after).
   { unfold paramPutAppendModel in Append.
     repeat match type of Append with context[if ?b then _ else _]=>destruct b;try discriminate end.
     injection Append as Memory;subst after;apply param_frame_write. }
   assert(Count':U(add count(W 1))=Z.of_nat(List.length(acc++[value]))).
   { rewrite Advanced,Count,length_app,Nat2Z.inj_add;reflexivity. }
   destruct(IH after next(add count(W 1))returned final(acc++[value])
    (param_small_frame _ _ Frame Small)Room' Count' Output Run)as[values[Reads[Length Contents]]].
   rewrite(param_read_fuel_frame fuel m after next Frame)in Reads.
   exists((id,value)::values);rewrite Reads;split;[reflexivity|].
   cbn[map snd];rewrite <-app_assoc in Length,Contents;exact(conj Length Contents).
Qed.
Theorem param_put_model_readback fuel m start values final:
 ParamReady m->paramPutModel fuel m start=Some(values,final)->
 exists entries base count,values=[base;count] /\ld64 m(tier0 68)(W 0)=Ok base /\
 paramReadFuel fuel m(add start(W 1))=Some entries /\U count=Z.of_nat(List.length entries) /\
 paramWords final base count=map snd entries.
Proof.
 intros[Small Ready]Run;unfold paramPutModel in Run;destruct(eqb(len64 m(tier0 68))(W 0));[discriminate|].
 destruct(ld64 m(tier0 68)(W 0))as[base|error]eqn:Base;[|discriminate].
 pose proof(front_id_ld64 m(tier0 68)(W 0)base Base)as Header.
 rewrite Header in Ready.
 destruct(paramPutFuel fuel m base(add start(W 1))(W 0))as[[count after]|]eqn:Loop;[|discriminate].
 injection Run as Values Final;subst values final.
 assert(Room:ParamRoom m base(W 0))by(unfold ParamRoom;change(U(W 0))with 0;lia).
 destruct(param_put_fuel_values fuel m base(add start(W 1))(W 0)count after[]
 Small Room eq_refl ltac:(intros n Bad;cbn in Bad;lia)Loop)as[entries[Read[Length Contents]]].
 cbn[app]in Length,Contents;exists entries,base,count;split;[reflexivity|split;[reflexivity|split;[exact Read|split]]].
 - rewrite length_map in Length;exact Length.
 - apply param_values_words;assumption.
Qed.
End AguaLFrontParamPutReadback.
Print Assumptions AguaLFrontParamPutReadback.param_put_model_readback.
