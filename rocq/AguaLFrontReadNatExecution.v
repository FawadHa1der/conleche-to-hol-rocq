(** Complete successful read_nat execution follows its actual sentinel,
    packed-one/packed-two dispatch, and checked scalar fallback. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
 AguaLFrontReadNatCode AguaLFrontReadNatPacked AguaLFrontReadNatScalar.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
 AguaLFrontReadNatCode AguaLFrontReadNatPacked AguaLFrontReadNatScalar.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontReadNatExecution.
Definition readNatModel fuel m index ending:=
 if U(add index(W 18))<?U ending then Some(W 18446744073709551615)else
 let width:=sub(sub ending index)(W 1)in
 if (U(W 8)<=?U ending)&&(U ending<=?U(len8 m 243))then
 if U width<?U(W 8)then Some(readOneValue m ending width)else
 if (U width<?U(W 16))&&(U(W 16)<=?U ending)then Some(readTwoValue m ending width)else
 readScalar fuel m index ending(W 0)
 else readScalar fuel m index ending(W 0).
Local Opaque word byte U W add sub evalBin len8 readNatOne readNatTwo readNatLoop.
Lemma read_nat_tail p fuel state signal final : locals state 2=W 0 ->
 step p(exec p fuel)(Seq readNatLoop(Return[Const(W 0)]))state=Ok(signal,final) ->
 exists value,readScalar(Datatypes.S fuel)(heap state)(locals state 0)(locals state 1)(W 0)=Some value /\
 signal=Returned[value] /\ heap final=heap state.
Proof.
 intros Zero Run;cbn[step]in Run.
 destruct(step p(exec p fuel)readNatLoop state)as[[r mid]|error]eqn:Loop;cbn[bind]in Run;[|discriminate].
 change(exec p(Datatypes.S fuel)readNatLoop state=Ok(r,mid))in Loop.
 destruct(read_nat_scalar p(Datatypes.S fuel)state r mid Loop)as[value[Model[Returned[Memory End]]]].
 subst r;injection Run as Signal Output;subst signal final;exists value;rewrite Zero in Model;auto.
Qed.
Theorem read_nat_body p fuel state signal final : locals state 2=W 0 ->
 step p(exec p fuel)readNatBody state=Ok(signal,final) ->
 exists value,readNatModel(Datatypes.S fuel)(heap state)(locals state 0)(locals state 1)=Some value /\
 signal=Returned[value] /\ heap final=heap state.
Proof.
 intros Zero Run;unfold readNatBody in Run;unfold readNatModel.
 cbn[step evalC evalE evalCmp evalArgs bind]in Run.
 change(evalBin BAdd(locals state 0)(W 18))with(add(locals state 0)(W 18))in Run.
 destruct(U(add(locals state 0)(W 18))<?U(locals state 1))eqn:Long;
 cbn[step evalE evalC evalCmp evalArgs bind setLoc locals heap Nat.eqb]in Run.
 - injection Run as Signal Output;subst signal final;exists(W 18446744073709551615);repeat split;reflexivity.
 - change(evalBin BSub(evalBin BSub(locals state 1)(locals state 0))(W 1))with(sub(sub(locals state 1)(locals state 0))(W 1))in Run.
   set(width:=sub(sub(locals state 1)(locals state 0))(W 1))in *.
   set(ready:=setLoc state 3 width)in *.
   destruct(U(W 8)<=?U(locals state 1))eqn:Eight;
   cbn[bind]in Run;cbn[andb].
   + destruct(U(locals state 1)<=?U(len8(heap state)243))eqn:Inside;cbn[bind]in Run.
     * destruct(U width<?U(W 8))eqn:One;cbn[bind]in Run.
       -- destruct(step p(exec p fuel)readNatOne ready)as[[r mid]|error]eqn:First;cbn[bind]in Run;[|discriminate].
          destruct(read_nat_one p(exec p fuel)ready r mid First)as[Returned Memory].
          subst r;cbn[bind]in Run;injection Run as Signal Output;subst signal final.
          exists(readOneValue(heap state)(locals state 1)width);repeat split;assumption||reflexivity.
       -- cbn[ready setLoc locals Nat.eqb]in Run. destruct(U width<?U(W 16))eqn:Small;cbn[bind]in Run.
          ++ destruct(U(W 16)<=?U(locals state 1))eqn:Sixteen;cbn[bind]in Run;cbn[andb].
             ** destruct(step p(exec p fuel)readNatTwo ready)as[[r mid]|error]eqn:Second;cbn[bind]in Run;[|discriminate].
                destruct(read_nat_two p(exec p fuel)ready r mid Second)as[Returned Memory].
                subst r;cbn[bind]in Run;injection Run as Signal Output;subst signal final.
                exists(readTwoValue(heap state)(locals state 1)width);repeat split;assumption||reflexivity.
             ** exact(read_nat_tail p fuel ready signal final Zero Run).
          ++ exact(read_nat_tail p fuel ready signal final Zero Run).
     * exact(read_nat_tail p fuel ready signal final Zero Run).
   + exact(read_nat_tail p fuel ready signal final Zero Run).
Qed.
Theorem read_nat_invoke p fuel name state index ending values final :
 lookup p name=Some exactReadNat ->
 invoke p(exec p fuel)name[index;ending]state=Ok(values,final) ->
 exists value,readNatModel fuel(heap state)index ending=Some value /\ values=[value] /\ final=state.
Proof.
 intros Lookup Run;apply invoke_body with(fd:=exactReadNat)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Values Output]]]];destruct fuel;[discriminate|].
 change(step p(exec p fuel)readNatBody(State(heap state)(localsInit[index;ending]))=Ok(signal,last))in Body.
 destruct(read_nat_body p fuel(State(heap state)(localsInit[index;ending]))signal last eq_refl Body)as[value[Model[Signal Memory]]].
 subst signal;cbn[retVal]in Values;subst values final;exists value;split;[exact Model|split;[reflexivity|]].
 rewrite Memory;destruct state;reflexivity.
Qed.
Print Assumptions read_nat_invoke.
End AguaLFrontReadNatExecution.
