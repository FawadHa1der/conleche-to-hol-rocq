(** The original ROM writer rejects a wrapping input endpoint before its
    scan or copy; no caller-supplied machine-word input bound is needed. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLRomPutCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLRomPutCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLRomPutInput.
Local Opaque U W add sub scanN ld64 set64 copy8w.
Theorem add_guard_no_wrap a b:(U(add a b)<?U a)=false->U a+U b<wordModulus.
Proof.
 intro Guard;apply Z.ltb_ge in Guard;pose proof(U_range a)as A;pose proof(U_range b)as B.
 destruct(Z_lt_ge_dec(U a+U b)wordModulus)as[Fit|Wrap];[exact Fit|].
 assert(Mod:(U a+U b)mod wordModulus=U a+U b-wordModulus).
 { symmetry;apply Z.mod_unique with(q:=1);[left;lia|ring]. }
 rewrite add_unsigned,Mod in Guard;lia.
Qed.
Theorem rom_put_input p name classes fuel s start count values final:
 lookup p name=Some(exactRomPut classes)->
 invoke p(exec p fuel)name[start;count]s=Ok(values,final)->
 U start+U count<wordModulus.
Proof.
 intros Lookup Run;apply invoke_body with(fd:=exactRomPut classes)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Values Final]]]];destruct fuel as[|k];[discriminate|].
 change(step p(exec p k)(romPutBody classes)(State(heap s)(localsInit[start;count]))=Ok(signal,last))in Body.
 cbn[romPutBody step evalC evalE evalCmp evalBin bind localsInit nth locals heap]in Body.
 match type of Body with context[if ?guard then _ else _]=>destruct guard eqn:Guard end;
 cbn[bind step evalE]in Body;[discriminate|].
 match type of Body with context[if ?guard then _ else _]=>destruct guard eqn:NoWrap end;
 cbn[bind step evalE]in Body;[discriminate|].
 apply add_guard_no_wrap;exact NoWrap.
Qed.
End AguaLRomPutInput.
Print Assumptions AguaLRomPutInput.rom_put_input.
