(** Every successful loader updates the physical count exactly and preserves
    the initialized count/capacity invariant for subsequent declarations. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecordValue AguaLFrontIdGet
 AguaLFrontParamPutModel AguaLFrontParamPutFrame AguaLFrontParamPutRoom AguaLFrontParamReadModel.
Import X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecordValue AguaLFrontIdGet
 AguaLFrontParamPutModel AguaLFrontParamPutFrame AguaLFrontParamPutRoom AguaLFrontParamReadModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontParamPutReady.
Local Opaque U W add paramReadNext.
Theorem param_put_fuel_header fuel m base cursor count returned final:
 paramPutFuel fuel m base cursor count=Some(returned,final)->
 readWord final(tier0 68)(W 0)=add base returned.
Proof.
 revert m cursor count returned final;induction fuel as[|fuel IH];intros m cursor count returned final Run;[discriminate|].
 cbn[paramPutFuel]in Run;rewrite param_put_read_step in Run.
 destruct(paramReadNext m cursor)as[[|next|next id value]|]eqn:Read;cbn[paramPutFromRead]in Run;try discriminate.
 - unfold paramPutFinishModel in Run;destruct(bound(W 0)(words m(tier0 68)))eqn:Room;[|discriminate].
   injection Run as Count Final;subst returned final;apply read_word_here;exact Room.
 - eapply IH;exact Run.
 - unfold paramPutAppendModel in Run;repeat match type of Run with context[if ?b then _ else _]=>destruct b;try discriminate end.
   eapply IH;exact Run.
Qed.
Theorem param_put_model_ready fuel m start values final:
 ParamReady m->paramPutModel fuel m start=Some(values,final)->ParamReady final /\
 exists base count,values=cons base(cons count nil) /\ld64 m(tier0 68)(W 0)=Ok base /\readWord final(tier0 68)(W 0)=add base count.
Proof.
 intros[Small Ready]Run;pose proof(param_put_model_frame fuel m start values final Run)as Frame.
 unfold paramPutModel in Run;destruct(eqb(len64 m(tier0 68))(W 0));[discriminate|].
 destruct(ld64 m(tier0 68)(W 0))as[base|error]eqn:Base;[|discriminate].
 pose proof(front_id_ld64 m(tier0 68)(W 0)base Base)as Header;rewrite Header in Ready.
 destruct(paramPutFuel fuel m base(add start(W 1))(W 0))as[[count after]|]eqn:Loop;[|discriminate].
 injection Run as Values Final;subst values final.
 assert(Room:ParamRoom m base(W 0))by(unfold ParamRoom;change(U(W 0))with 0;lia).
 pose proof(param_put_fuel_room fuel m base(add start(W 1))(W 0)count after Small Room Loop)as Room'.
 pose proof(param_small_frame m after Frame Small)as Small'.
 pose proof(param_put_fuel_header fuel m base(add start(W 1))(W 0)count after Loop)as Header'.
 split;[split;[exact Small'|]|exists base,count;auto].
 rewrite Header',add_unsigned;unfold ParamRoom in Room';unfold ParamSmall in Small';rewrite Z.mod_small;pose proof(U_range base);pose proof(U_range count);lia.
Qed.
End AguaLFrontParamPutReady.
Print Assumptions AguaLFrontParamPutReady.param_put_model_ready.
