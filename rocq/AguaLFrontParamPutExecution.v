(** Exact complete lp_put invocation. All decimal and name-getter calls are
    derived from their concrete code, with no supplied child invocation oracle. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
 AguaLFrontParamPutCode AguaLFrontParamPutModel AguaLFrontParamPutWrites AguaLFrontParamPutNumber AguaLFrontParamPutLoop.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
 AguaLFrontParamPutCode AguaLFrontParamPutModel AguaLFrontParamPutWrites AguaLFrontParamPutNumber AguaLFrontParamPutLoop.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontParamPutExecution.
Local Opaque U W add paramPutLoop paramPutFuel.
Theorem param_put_body p fuel numName digitsName readName getName findName s signal final:
 ParamPutLookups p numName digitsName readName getName findName->locals s 3=W 0->
 step p(exec p fuel)(paramPutBody numName readName getName)s=Ok(signal,final)->
 exists values,signal=Returned values /\paramPutModel(Datatypes.S fuel)(heap s)(locals s 0)=Some(values,heap final).
Proof.
 intros Lookup Zero Run;cbn[paramPutBody step evalE evalArgs evalC evalCmp evalBin bind]in Run.
 destruct(eqb(len64(heap s)(tier0 68))(W 0))eqn:Room;cbn[bind step evalE]in Run;[discriminate|].
 destruct(ld64(heap s)(tier0 68)(W 0))as[base|error]eqn:Base;cbn[bind]in Run;[|discriminate].
 cbn[step evalE evalArgs evalC evalCmp evalBin bind setLoc heap locals Nat.eqb]in Run.
 set(ready:=setLoc(setLoc s 2 base)1(add(locals s 0)(W 1)))in *.
 destruct(step p(exec p fuel)(paramPutLoop numName readName getName)ready)as[[r middle]|error]eqn:Loop;
 cbn[bind]in Run;[|discriminate].
 change(exec p(Datatypes.S fuel)(paramPutLoop numName readName getName)ready=Ok(r,middle))in Loop.
 destruct(param_put_loop p numName digitsName readName getName findName Lookup(Datatypes.S fuel)ready r middle Loop)
 as[count[Returned[Model Keep]]].
 subst r;cbn[bind]in Run;injection Run as Signal Output;subst signal final.
 exists[base;count];split;[reflexivity|].
 unfold paramPutModel;rewrite Room,Base.
 cbn[ready setLoc locals heap Nat.eqb]in Model;rewrite Zero in Model;rewrite Model;reflexivity.
Qed.
Theorem param_put_invoke p fuel name numName digitsName readName getName findName s start values final:
 lookup p name=Some(exactParamPut numName readName getName)->
 ParamPutLookups p numName digitsName readName getName findName->
 invoke p(exec p fuel)name[start]s=Ok(values,final)->
 locals final=locals s /\paramPutModel fuel(heap s)start=Some(values,heap final).
Proof.
 intros Code Lookup Run;apply invoke_body with(fd:=exactParamPut numName readName getName)in Run;[|exact Code].
 destruct Run as[signal[last[Body[Values Output]]]];destruct fuel;[discriminate|].
 change(step p(exec p fuel)(paramPutBody numName readName getName)(State(heap s)(localsInit[start]))=Ok(signal,last))in Body.
 destruct(param_put_body p fuel numName digitsName readName getName findName(State(heap s)(localsInit[start]))signal last
 Lookup eq_refl Body)as[result[Signal Model]].
 subst signal final;cbn[retVal]in Values;subst values;split;[reflexivity|exact Model].
Qed.
End AguaLFrontParamPutExecution.
Print Assumptions AguaLFrontParamPutExecution.param_put_invoke.
