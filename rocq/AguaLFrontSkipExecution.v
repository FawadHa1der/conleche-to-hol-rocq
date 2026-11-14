(** Actual skip_ws/skip_digits statement execution retains its checked
    scan interval and preserves the complete caller state. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLFrontEscapeRun AguaLFrontSkipCode.
Import ListNotations X64Words AguaL AguaLStage AguaLFrontEscapeRun AguaLFrontSkipCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSkipExecution.
Local Opaque word byte U W add sub scanN len8.
Theorem skip_body p k classes s signal final :
  step p k(skipBody classes)s=Ok(signal,final) ->
  signal=Returned[skipValue(heap s)classes(locals s 0)] /\ heap final=heap s.
Proof.
 intro Run;unfold skipBody in Run;unfold skipValue,escapeScan.
 cbn[step evalC evalE evalCmp evalArgs bind setLoc locals heap src8 Nat.eqb]in Run.
 destruct(U(locals s 0)<?U(len8(heap s)243))eqn:Inside;
   cbn[step evalC evalE evalCmp evalArgs bind setLoc locals heap src8 Nat.eqb]in Run.
 - destruct((U(locals s 0)<=?U(len8(heap s)243))&&
     (U(len8(heap s)243)<=?Z.of_nat(List.length(bytes(heap s)243))))eqn:Bounds;
     cbn[bind step evalE evalArgs setLoc locals heap Nat.eqb]in Run;[|discriminate].
   injection Run as Signal State;subst signal final;split;reflexivity.
 - injection Run as Signal State;subst signal final;split;reflexivity.
Qed.
Theorem skip_invoke p fuel classes name s index values final :
  lookup p name=Some(exactSkip classes) ->
  invoke p(exec p fuel)name[index]s=Ok(values,final) ->
  values=[skipValue(heap s)classes index] /\ final=s.
Proof.
 intros Lookup Run;apply invoke_body with(fd:=exactSkip classes)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Values Final]]]];destruct fuel;[discriminate|].
 change(step p(exec p fuel)(skipBody classes)(State(heap s)(localsInit[index]))=Ok(signal,last))in Body.
 destruct(skip_body p(exec p fuel)classes(State(heap s)(localsInit[index]))signal last Body)as[Signal Memory].
 subst signal;cbn[retVal]in Values;subst values final;split;[reflexivity|].
 rewrite Memory;destruct s;reflexivity.
Qed.
Print Assumptions skip_invoke.
End AguaLFrontSkipExecution.
