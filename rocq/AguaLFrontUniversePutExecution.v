(** The original complete ls_put invocation computes a physical pool slice.
    All decimal and source-ID child calls follow from exact code lookups. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPool
 AguaLFrontIdGet AguaLFrontUniversePutCode AguaLFrontUniversePutModel AguaLFrontUniversePutWrites
 AguaLFrontUniversePutNumber AguaLFrontUniversePutLoop.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPool
 AguaLFrontIdGet AguaLFrontUniversePutCode AguaLFrontUniversePutModel AguaLFrontUniversePutWrites
 AguaLFrontUniversePutNumber AguaLFrontUniversePutLoop.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUniversePutExecution.
Local Opaque U W add universePutLoop universePutFuel.
Theorem universe_put_body p fuel numName digitsName readName getName findName s signal final:
 UniversePutLookups p numName digitsName readName getName findName->locals s 3=W 0->
 step p(exec p fuel)(universePutBody numName readName getName)s=Ok(signal,final)->
 exists values,signal=Returned values /\universePutModel(Datatypes.S fuel)(heap s)(locals s 0)=Some(values,heap final).
Proof.
 intros Lookup Zero Run;cbn[universePutBody step evalE evalArgs evalC evalCmp evalBin bind]in Run.
 destruct(ld64(heap s)(tier0 1)(W 0))as[top|error]eqn:Top;cbn[bind]in Run;[|discriminate].
 pose proof(front_id_ld64(heap s)(tier0 1)(W 0)top Top)as TopValue.
 change(poolTop(heap s)=top)in TopValue.
 cbn[step evalE evalArgs evalC evalCmp evalBin bind setLoc heap locals Nat.eqb]in Run.
 change(W(Z.shiftr(U top)(U(W 40)mod 64)))with(poolTier top)in Run.
 change(W(Z.land(U top)(U(W 1099511627775))))with(poolIndex top)in Run.
 destruct(U(len64(heap s)(tierA 0(poolTier top)))<?U(poolIndex top))eqn:Room;
 cbn[bind step evalE evalBin setLoc locals Nat.eqb]in Run;[discriminate|].
 set(ready:=setLoc(setLoc(setLoc(setLoc s 2 top)8(poolTier top))9(poolIndex top))1(add(locals s 0)(W 1)))in *.
 destruct(step p(exec p fuel)(universePutLoop numName readName getName)ready)as[[r middle]|error]eqn:Loop;
 cbn[bind]in Run;[|discriminate].
 change(exec p(Datatypes.S fuel)(universePutLoop numName readName getName)ready=Ok(r,middle))in Loop.
 destruct(universe_put_loop p numName digitsName readName getName findName Lookup(Datatypes.S fuel)ready r middle Loop)
  as[count[Returned[Model Keep]]].
 subst r;cbn[bind]in Run;injection Run as Signal Output;subst signal final.
 exists[top;count];split;[reflexivity|].
 unfold universePutModel;rewrite TopValue,Room.
 cbn[ready setLoc locals heap Nat.eqb]in Model;rewrite Zero in Model;rewrite Model;reflexivity.
Qed.
Theorem universe_put_invoke p fuel name numName digitsName readName getName findName s start values final:
 lookup p name=Some(exactUniversePut numName readName getName)->
 UniversePutLookups p numName digitsName readName getName findName->
 invoke p(exec p fuel)name[start]s=Ok(values,final)->
 locals final=locals s /\universePutModel fuel(heap s)start=Some(values,heap final).
Proof.
 intros Code Lookup Run;apply invoke_body with(fd:=exactUniversePut numName readName getName)in Run;[|exact Code].
 destruct Run as[signal[last[Body[Values Output]]]];destruct fuel;[discriminate|].
 change(step p(exec p fuel)(universePutBody numName readName getName)(State(heap s)(localsInit[start]))=Ok(signal,last))in Body.
 destruct(universe_put_body p fuel numName digitsName readName getName findName(State(heap s)(localsInit[start]))signal last
  Lookup eq_refl Body)as[result[Signal Model]].
 subst signal final;cbn[retVal]in Values;subst values;split;[reflexivity|exact Model].
Qed.
End AguaLFrontUniversePutExecution.
Print Assumptions AguaLFrontUniversePutExecution.universe_put_invoke.
