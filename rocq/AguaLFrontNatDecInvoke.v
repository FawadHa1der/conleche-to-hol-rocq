(** Whole original nat_dec invocation, including local initialization,
    checked pool-top load, capacity guard, full loop, publication and return. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPool
 AguaLFrontNatLiteralArithmeticCode AguaLFrontNatDecCode AguaLFrontNatDecModel AguaLFrontNatDecWrites AguaLFrontNatDecCalculate AguaLFrontNatDecLoop.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPool
 AguaLFrontNatLiteralArithmeticCode AguaLFrontNatDecCode AguaLFrontNatDecModel AguaLFrontNatDecWrites AguaLFrontNatDecCalculate AguaLFrontNatDecLoop.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatDecInvoke.
Local Opaque U W add poolTier poolIndex natDecLoop natDecFinish.
Theorem nat_dec_invoke p name chunkName madName fuel s start ending returned final:
 lookup p name=Some(exactNatDec chunkName madName)->lookup p chunkName=Some exactDecChunk->lookup p madName=Some exactNatMad->
 invoke p(exec p fuel)name[start;ending]s=Ok(returned,final)->
 locals final=locals s /\natDecModel fuel(heap s)start ending=Some(returned,heap final).
Proof.
 intros Lookup Chunk Mad Run;apply invoke_body with(fd:=exactNatDec chunkName madName)in Run;[|exact Lookup].
 destruct Run as(signal & last & Body & Values & Final);destruct fuel as[|fuel];[discriminate|].
 cbn[exactNatDec body exec step evalE heap bind]in Body;unfold ld64 in Body.
 destruct(getZ(words(heap s)(tier0 1))(U(W 0)))as[offset|]eqn:Read;
 cbn[checked mapResult bind step evalE evalC evalCmp setLoc heap locals localsInit getD Nat.eqb]in Body;[|discriminate].
 change(evalBin BShr offset(W 40))with(poolTier offset)in Body.
 change(evalBin BAnd offset(W 1099511627775))with(poolIndex offset)in Body.
 destruct(U(len64(heap s)(tierA 0(poolTier offset)))<?U(poolIndex offset))eqn:Capacity;cbn[step evalE bind]in Body;[discriminate|].
 set(ready:=setLoc(setLoc(setLoc(setLoc(State(heap s)(localsInit[start;ending]))2 offset)9(poolTier offset))10(poolIndex offset))4 start)in *.
 change(bind(step p(exec p fuel)(natDecLoop chunkName madName)ready)(fun r=>let '(sig,next):=r in
 match sig with Normal=>step p(exec p fuel)natDecFinish next|_=>Ok(sig,next)end)=Ok(signal,last))in Body.
 destruct(step p(exec p fuel)(natDecLoop chunkName madName)ready)as[[loopSignal middle]|error]eqn:Loop;cbn[bind]in Body;[|discriminate].
 destruct(nat_dec_loop p chunkName madName Chunk Mad(Datatypes.S fuel)ready loopSignal middle Loop)as[Normal[Keep Model]].
 subst loopSignal;cbn[bind]in Body.
 destruct(nat_dec_finish p(exec p fuel)middle signal last Body)as[Signal[Locals Finish]].
 subst signal;cbn[retVal]in Values.
 assert(Offset:locals middle 2=offset)by(rewrite(Keep 2%nat ltac:(simpl;tauto));reflexivity).
 rewrite Offset in Values,Finish;subst returned final;split;[reflexivity|].
 unfold natDecModel;rewrite Read,Capacity;change(natDecLoopModel(Datatypes.S fuel)(heap s)offset(W 0)start ending(poolTier offset)(poolIndex offset)=Some(locals middle 3,heap middle))in Model.
 rewrite Model,Finish;reflexivity.
Qed.
End AguaLFrontNatDecInvoke.
Print Assumptions AguaLFrontNatDecInvoke.nat_dec_invoke.
