(** Complete actual key_end execution, preserving checked scan/load failures
    and returning zero on escaped/control/unterminated keys. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaHandleBitOps AguaLFrontEscapeRun AguaLFrontKeyEndCode.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaHandleBitOps AguaLFrontEscapeRun AguaLFrontKeyEndCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontKeyEndExecution.
Local Opaque U W B UB word byte len8 scanN.
Theorem key_end_body p k s signal final :
 step p k keyEndBody s=Ok(signal,final) ->
 signal=Returned[keyEndValue(heap s)(locals s 0)] /\ heap final=heap s.
Proof.
 intro Run;unfold keyEndBody in Run;unfold keyEndValue,escapeScan.
 cbn[step evalC evalE evalCmp evalArgs bind]in Run.
 destruct(U(len8(heap s)243)<=?U(locals s 0))eqn:Outside;cbn[bind step evalE evalArgs]in Run.
 - injection Run as Signal State;subst signal final;split;reflexivity.
 - cbn[src8]in Run.
   destruct((U(locals s 0)<=?U(len8(heap s)243))&&
    (U(len8(heap s)243)<=?Z.of_nat(List.length(bytes(heap s)243))))eqn:Bounds;
    cbn[bind step evalC evalE evalCmp setLoc locals heap Nat.eqb]in Run;[|discriminate].
   set(ending:=W(scanN(bytes(heap s)243)keyClasses(U(locals s 0))(U(len8(heap s)243))))in *.
   destruct(U ending<?U(len8(heap s)243))eqn:Inside;cbn[bind step evalC evalE evalCmp]in Run.
   + unfold ld8 in Run;cbn[setLoc heap]in Run.
     destruct(getZ(bytes(heap s)243)(U ending))as[b|]eqn:Read;cbn[bind checked mapResult]in Run;[|discriminate].
     unfold getD;rewrite Read;cbn[option_map].
     unfold X64Words.eqb in Run;rewrite(word_constant_value(UB b))in Run
      by(pose proof(UB_range b);unfold wordModulus;lia).
     change(U(W 34))with 34 in Run.
     destruct(UB b=?34);cbn[bind step evalArgs evalE setLoc locals Nat.eqb]in Run;
      injection Run as Signal State;subst signal final;split;reflexivity.
   + cbn[step evalArgs evalE bind]in Run;injection Run as Signal State;subst signal final;split;reflexivity.
Qed.
Theorem key_end_invoke p fuel name s index values final :lookup p name=Some exactKeyEnd ->
 invoke p(exec p fuel)name[index]s=Ok(values,final) ->
 values=[keyEndValue(heap s)index] /\ final=s.
Proof.
 intros Lookup Run;apply invoke_body with(fd:=exactKeyEnd)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Values Final]]]];destruct fuel;[discriminate|].
 change(step p(exec p fuel)keyEndBody(State(heap s)(localsInit[index]))=Ok(signal,last))in Body.
 destruct(key_end_body p(exec p fuel)(State(heap s)(localsInit[index]))signal last Body)as[Signal Memory].
 subst signal;cbn[retVal]in Values;subst values final;split;[reflexivity|].
 rewrite Memory;destruct s;reflexivity.
Qed.
Print Assumptions key_end_invoke.
End AguaLFrontKeyEndExecution.
