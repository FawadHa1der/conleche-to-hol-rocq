(** Whole original nat_mad invocation initializes the physical pool tier/base,
    executes every checked limb update, and returns the propagated carry. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaPool AguaLFrontNatLiteralArithmeticCode AguaLFrontNatMadModel.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaPool AguaLFrontNatLiteralArithmeticCode AguaLFrontNatMadModel.
Unset Implicit Arguments.
Module AguaLFrontNatMadInvoke.
Theorem nat_mad_invoke p name fuel s offset length multiplier carry returned final:
 lookup p name=Some exactNatMad->invoke p(exec p fuel)name[offset;length;multiplier;carry]s=Ok(returned,final)->
 locals final=locals s /\exists value,returned=[value] /\
 natMadModel fuel(heap s)offset length multiplier carry(W 0)(poolTier offset)(poolIndex offset)=Some(value,heap final).
Proof.
 intros Lookup Run;apply invoke_body with(fd:=exactNatMad)in Run;[|exact Lookup].
 destruct Run as(signal & last & Body & Values & Final);destruct fuel as[|fuel];[discriminate|].
 cbn[exactNatMad body exec step evalE bind]in Body.
 set(ready:=setLoc(setLoc(State(heap s)(localsInit[offset;length;multiplier;carry]))7(poolTier offset))8(poolIndex offset)).
 change(bind(step p(exec p fuel)natMadLoop ready)(fun r=>let '(signal,next):=r in
 match signal with Normal=>step p(exec p fuel)(Return[Var 3])next|_=>Ok(signal,next)end)=Ok(signal,last))in Body.
 destruct(step p(exec p fuel)natMadLoop ready)as[[loopSignal middle]|error]eqn:Loop;cbn[bind]in Body;[|discriminate].
 destruct(nat_mad_loop p(Datatypes.S fuel)ready loopSignal middle Loop)as(Normal & Offset & Length & Mult & Tier & Base & Model).
 subst loopSignal;cbn[step evalArgs evalE bind]in Body;injection Body as Signal Last;subst signal last.
 cbn[retVal]in Values;subst final;split;[reflexivity|].
 exists(locals middle 3);split;[exact Values|exact Model].
Qed.
End AguaLFrontNatMadInvoke.
Print Assumptions AguaLFrontNatMadInvoke.nat_mad_invoke.
