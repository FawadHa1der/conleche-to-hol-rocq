(** Successful execution of the real UTF8 character decoder is exactly
    its finite-word model. Physical input reads remain checked operations. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLFrontUtf8CharCode AguaLFrontUtf8CharModel.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
  AguaLFrontUtf8CharCode AguaLFrontUtf8CharModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUtf8CharExecution.
Local Opaque word byte U W B UB add sub.
Theorem utf8_char_body p k s signal final :
  step p k utf8CharBody s=Ok(signal,final) ->
  signal=Returned[fst(utf8CharModel(heap s)(locals s 0)(locals s 1));
    snd(utf8CharModel(heap s)(locals s 0)(locals s 1))] /\ heap final=heap s.
Proof.
  intro Run;unfold utf8CharBody,utf8CharBad,utf8Char2Body,utf8Char3Body,utf8Char4Body,
    utf8CharGuard,utf8CharLoad,utf8CharAt,utf8ContinuationBad,utf8Char3Bad,utf8Char4Bad,
    utf8Char2Value,utf8Char3Value,utf8Char4Value,utf8Shift,utf8Mask in Run.
  unfold utf8CharModel,utf8InputByte,utf8BadWord,utf8Char2Word,utf8Char3Word,utf8Char4Word,
    utf8ShiftWord,utf8MaskWord.
  repeat first[progress cbn[utf8CharBad utf8ContinuationBad step evalC evalE evalCmp evalBin evalArgs bind setLoc locals heap Nat.eqb ld8 mapResult checked]in Run
    |progress unfold ld8,mapResult,checked in Run
    |match type of Run with context[if ?test then _ else _]=>destruct test eqn:? end
    |match type of Run with context[getZ ?xs ?i]=>destruct(getZ xs i)eqn:? end
    |discriminate].
  all:unfold getD;repeat match goal with H:getZ _ _=Some _|-_=>progress rewrite H end.
  all:cbn[evalBin].
  all:repeat match goal with H:?test=true|-_=>progress rewrite H|H:?test=false|-_=>progress rewrite H end.
  all:cbn[orb andb fst snd].
  all:injection Run as Signal State;subst signal final;split;reflexivity.
Qed.
Theorem utf8_char_invoke p fuel name s index ending values final :
  lookup p name=Some exactUtf8Char ->
  invoke p(exec p fuel)name[index;ending]s=Ok(values,final) ->
  values=[fst(utf8CharModel(heap s)index ending);snd(utf8CharModel(heap s)index ending)] /\ final=s.
Proof.
  intros Lookup Run;apply invoke_body with(fd:=exactUtf8Char)in Run;[|exact Lookup].
  destruct Run as[signal[last[Body[Values Final]]]];destruct fuel;[discriminate|].
  change(step p(exec p fuel)utf8CharBody(State(heap s)(localsInit[index;ending]))=Ok(signal,last))in Body.
  destruct(utf8_char_body p(exec p fuel)(State(heap s)(localsInit[index;ending]))signal last Body)as[Signal Memory].
  subst signal;cbn[retVal]in Values;subst values final;split;[reflexivity|].
  rewrite Memory;destruct s;reflexivity.
Qed.
Print Assumptions utf8_char_invoke.
End AguaLFrontUtf8CharExecution.
