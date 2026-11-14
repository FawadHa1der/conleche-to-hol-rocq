(** Complete actual value_at execution, preserving checked byte loads and
    the original-key failure sentinel rather than replacing it with zero. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaHandleBitOps
 AguaLFrontSkipCode AguaLFrontSkipExecution AguaLFrontValueAtCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaHandleBitOps
 AguaLFrontSkipCode AguaLFrontSkipExecution AguaLFrontValueAtCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontValueAtExecution.
Local Opaque U W B UB word byte skipValue len8.
Theorem value_at_body p fuel skipName s signal final :lookup p skipName=Some(exactSkip whitespaceClasses) ->
 step p(exec p fuel)(valueAtBody skipName)s=Ok(signal,final) ->
 signal=Returned[valueAtValue(heap s)(locals s 0)(locals s 1)] /\ heap final=heap s.
Proof.
 intros Skip Run;unfold valueAtBody in Run;unfold valueAtValue.
 cbn[step evalArgs evalE bind]in Run.
 change(evalBin BAdd(locals s 1)(W 1))with(add(locals s 1)(W 1))in Run.
 destruct(invoke p(exec p fuel)skipName[add(locals s 1)(W 1)]s)as[[values after]|error]eqn:First;cbn[bind]in Run;[|discriminate].
 destruct(skip_invoke p fuel whitespaceClasses skipName s(add(locals s 1)(W 1))values after Skip First)as[Values Same].
 subst values after;cbn[step evalC evalE evalCmp bind setLocs setLoc locals heap Nat.eqb hd tl]in Run.
 set(q:=skipValue(heap s)whitespaceClasses(add(locals s 1)(W 1)))in *.
 destruct(U q<?U(len8(heap s)243))eqn:Inside;cbn[andb bind]in Run|-*.
 - unfold ld8 in Run;cbn[setLoc heap]in Run.
   destruct(getZ(bytes(heap s)243)(U q))as[b|]eqn:Read;cbn[bind checked mapResult]in Run;[|discriminate].
   unfold getD;rewrite Read;cbn[option_map];unfold X64Words.eqb in Run.
   rewrite(word_constant_value(UB b))in Run by(pose proof(UB_range b);unfold wordModulus;lia).
   change(U(W 58))with 58 in Run.
   destruct(UB b=?58)eqn:Colon;cbn[step evalArgs evalE bind]in Run.
   + cbn[setLoc locals Nat.eqb]in Run.
     change(evalBin BAdd q(W 1))with(add q(W 1))in Run.
     destruct(invoke p(exec p fuel)skipName[add q(W 1)](setLoc s 2 q))as[[values after]|error]eqn:Second;cbn[bind]in Run;[|discriminate].
     destruct(skip_invoke p fuel whitespaceClasses skipName(setLoc s 2 q)(add q(W 1))values after Skip Second)as[Values Same].
     subst values after;cbn[step evalArgs evalE bind setLocs setLoc locals heap Nat.eqb hd tl]in Run.
     injection Run as Signal State;subst signal final;split;reflexivity.
   + cbn[step evalArgs evalE bind setLoc locals Nat.eqb]in Run;injection Run as Signal State;subst signal final;split;reflexivity.
 - cbn[step evalArgs evalE bind setLoc locals Nat.eqb]in Run;injection Run as Signal State;subst signal final;split;reflexivity.
Qed.
Theorem value_at_invoke p fuel name skipName s index ending values final :
 lookup p name=Some(exactValueAt skipName) ->lookup p skipName=Some(exactSkip whitespaceClasses) ->
 invoke p(exec p fuel)name[index;ending]s=Ok(values,final) ->
 values=[valueAtValue(heap s)index ending] /\ final=s.
Proof.
 intros Lookup Skip Run;apply invoke_body with(fd:=exactValueAt skipName)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Values Final]]]];destruct fuel;[discriminate|].
 change(step p(exec p fuel)(valueAtBody skipName)(State(heap s)(localsInit[index;ending]))=Ok(signal,last))in Body.
 destruct(value_at_body p fuel skipName(State(heap s)(localsInit[index;ending]))signal last Skip Body)as[Signal Memory].
 subst signal;cbn[retVal]in Values;subst values final;split;[reflexivity|].
 rewrite Memory;destruct s;reflexivity.
Qed.
Print Assumptions value_at_invoke.
End AguaLFrontValueAtExecution.
