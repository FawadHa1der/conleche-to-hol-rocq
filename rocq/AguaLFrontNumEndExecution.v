(** Complete actual num_end execution, using the proved skip_digits
    call and retaining the checked byte read in its nonempty branch. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaHandleBitOps
  AguaLFrontSkipCode AguaLFrontSkipExecution AguaLFrontNumEndCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaHandleBitOps
  AguaLFrontSkipCode AguaLFrontSkipExecution AguaLFrontNumEndCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNumEndExecution.
Local Opaque word byte U W B UB add skipValue.
Theorem num_end_body p fuel digitsName state signal final :
 lookup p digitsName=Some(exactSkip decimalClasses) ->
 step p(exec p fuel)(numEndBody digitsName)state=Ok(signal,final) ->
 signal=Returned[numEndValue(heap state)(locals state 0)] /\ heap final=heap state.
Proof.
 intros Digits Run;cbn[numEndBody step evalArgs evalE bind]in Run.
 destruct(invoke p(exec p fuel)digitsName[locals state 0]state)as[[values ready]|error]eqn:Call;
 cbn[bind]in Run;[|discriminate].
 destruct(skip_invoke p fuel decimalClasses digitsName state(locals state 0)values ready Digits Call)as[Values Same].
 subst ready values;cbn[setLocs setLoc locals Nat.eqb hd tl step evalC evalE evalCmp X64Words.eqb evalArgs bind]in Run.
 unfold X64Words.eqb in Run; cbn [ld8 heap setLoc evalBin] in Run.
 unfold numEndValue;destruct(U(skipValue(heap state)decimalClasses(locals state 0))=?U(locals state 0))eqn:Empty;
 cbn[step evalArgs evalE setLoc locals Nat.eqb bind]in Run.
 - injection Run as Signal Output;subst signal final;split;reflexivity.
 - unfold ld8 in Run;cbn[heap setLoc]in Run.
   destruct(getZ(bytes(heap state)243)(U(locals state 0)))as[b|]eqn:Read;
   cbn[bind checked mapResult]in Run;[|discriminate].
   unfold getD;rewrite Read;cbn[option_map].
   rewrite(word_constant_value(UB b))in Run by(pose proof(UB_range b);unfold wordModulus;lia).
   change(U(W 48))with 48 in Run.
   repeat match type of Run with context[if ?test then _ else _]=>destruct test eqn:?;
    cbn[step evalC evalE evalCmp X64Words.eqb evalBin evalArgs bind setLoc locals Nat.eqb negb]in Run;try discriminate end;
    injection Run as Signal Output;subst signal final;split;reflexivity.
Qed.
Theorem num_end_invoke p fuel name digitsName state index values final :
 lookup p name=Some(exactNumEnd digitsName) -> lookup p digitsName=Some(exactSkip decimalClasses) ->
 invoke p(exec p fuel)name[index]state=Ok(values,final) ->
 values=[numEndValue(heap state)index] /\ final=state.
Proof.
 intros Lookup Digits Run;apply invoke_body with(fd:=exactNumEnd digitsName)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Values Output]]]];destruct fuel;[discriminate|].
 change(step p(exec p fuel)(numEndBody digitsName)(State(heap state)(localsInit[index]))=Ok(signal,last))in Body.
 destruct(num_end_body p fuel digitsName(State(heap state)(localsInit[index]))signal last Digits Body)as[Signal Memory].
 subst signal;cbn[retVal]in Values;subst values final;split;[reflexivity|].
 rewrite Memory;destruct state;reflexivity.
Qed.
Print Assumptions num_end_invoke.
End AguaLFrontNumEndExecution.
