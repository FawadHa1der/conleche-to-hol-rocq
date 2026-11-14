(** Actual has_escape execution preserves memory and returns its exact
    bounded optimized scan predicate, including the observed length clamp. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLFrontEscapeRun AguaLFrontHasEscapeCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLFrontEscapeRun AguaLFrontHasEscapeCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontHasEscapeExecution.
Local Opaque word byte U W add sub scanN len8.
Theorem has_escape_body p k classes s signal final :
  step p k(hasEscapeBody classes)s=Ok(signal,final) ->
  signal=Returned[hasEscapeValue(heap s)classes(locals s 0)(locals s 1)] /\ heap final=heap s.
Proof.
  intro Run;unfold hasEscapeBody in Run;unfold hasEscapeValue,hasEscapeEnd.
  cbn[step evalC evalE evalCmp evalArgs bind setLoc locals heap src8 Nat.eqb]in Run.
  destruct(U(len8(heap s)243)<?U(locals s 1))eqn:Clamp;
    cbn[step evalC evalE evalCmp evalArgs bind setLoc locals heap src8 Nat.eqb]in Run;
    unfold escapeScan;
    repeat match type of Run with context[if ?test then _ else _]=>destruct test eqn:?;
      cbn[step evalC evalE evalCmp evalArgs bind setLoc locals heap src8 Nat.eqb]in Run;try discriminate end;
    injection Run as Signal State;subst signal final;split;reflexivity.
Qed.
Theorem has_escape_invoke p fuel classes name s index ending values final :
  lookup p name=Some(exactHasEscape classes) ->
  invoke p(exec p fuel)name[index;ending]s=Ok(values,final) ->
  values=[hasEscapeValue(heap s)classes index ending] /\ final=s.
Proof.
  intros Lookup Run;apply invoke_body with(fd:=exactHasEscape classes)in Run;[|exact Lookup].
  destruct Run as[signal[last[Body[Values Final]]]];destruct fuel;[discriminate|].
  change(step p(exec p fuel)(hasEscapeBody classes)(State(heap s)(localsInit[index;ending]))=Ok(signal,last))in Body.
  destruct(has_escape_body p(exec p fuel)classes(State(heap s)(localsInit[index;ending]))signal last Body)as[Signal Memory].
  subst signal;cbn[retVal]in Values;subst values final;split;[reflexivity|].
  rewrite Memory;destruct s;reflexivity.
Qed.
Print Assumptions has_escape_invoke.
End AguaLFrontHasEscapeExecution.
