(** The original parameter loader derives its exact allocated slice and
    unsigned count growth from its actual capacity guards. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontIdGet
 AguaLFrontParamPutModel AguaLFrontParamPutFrame AguaLFrontParamPutRoom AguaLFrontParamPutReady AguaLFrontParamSlice.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontIdGet
 AguaLFrontParamPutModel AguaLFrontParamPutFrame AguaLFrontParamPutRoom AguaLFrontParamPutReady AguaLFrontParamSlice.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontParamAllocation.
Local Opaque U W add.
Theorem param_put_allocation fuel m start values final:
 ParamReady m->paramPutModel fuel m start=Some(values,final)->
 exists base count,values=[base;count]/\readWord m(tier0 68)(W 0)=base/\
 U(readWord final(tier0 68)(W 0))=U base+U count/\ParamSlice final base count/\
 U(readWord m(tier0 68)(W 0))<=U(readWord final(tier0 68)(W 0)).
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
 assert(Count:U(readWord after(tier0 68)(W 0))=U base+U count).
 { rewrite Header',add_unsigned;unfold ParamRoom in Room';unfold ParamSmall in Small';apply Z.mod_small;pose proof(U_range base);pose proof(U_range count);lia. }
 exists base,count;split;[reflexivity|split;[exact Header|split;[exact Count|split]]].
 - unfold ParamSlice;rewrite Count;lia.
 - rewrite Header,Count;pose proof(U_range count);lia.
Qed.
End AguaLFrontParamAllocation.
Print Assumptions AguaLFrontParamAllocation.param_put_allocation.
