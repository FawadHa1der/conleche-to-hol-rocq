(** Successful literal built-in execution exposes both actual calls and the
    intervening checked count store; no stage observation is assumed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBuiltinPreludeCode.
Import ListNotations X64Words AguaL AguaLStage AguaLBuiltinPreludeCode.
Unset Implicit Arguments.
Module AguaLBuiltinPreludeExecution.
Local Opaque invoke exec set64 W U.
Theorem builtin_prelude_invoke p name parseName resetName fuel s values final:
 lookup p name=Some(exactBuiltinPrelude parseName resetName)->
 invoke p(exec p fuel)name[]s=Ok(values,final)->
 exists k parsedValues parsed count resetValues resetFinal,
 fuel=Datatypes.S k/\
 invoke p(exec p k)parseName[](State(heap s)(localsInit[]))=Ok(parsedValues,parsed)/\
 ld64(heap parsed)(tier0 67)(W 0)=Ok count/\bound(W 240)(words(heap parsed)(tier0 1))=true/\
 invoke p(exec p k)resetName[](preludeMarkedState parsed parsedValues count)=Ok(resetValues,resetFinal)/\
 values=[W 0]/\final=State(heap resetFinal)(locals s).
Proof.
 intros Lookup Run;apply invoke_body with(fd:=exactBuiltinPrelude parseName resetName)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Values Final]]]];destruct fuel as[|k];[discriminate|].
 change(step p(exec p k)(builtinPreludeBody parseName resetName)(State(heap s)(localsInit[]))=Ok(signal,last))in Body.
 cbn[builtinPreludeBody step evalArgs bind]in Body.
 destruct(invoke p(exec p k)parseName[](State(heap s)(localsInit[])))as[[parsedValues parsed]|error]eqn:Parsed;cbn[bind]in Body;[|discriminate].
 cbn[builtinPreludeTail step evalC evalE evalArgs bind]in Body.
 destruct(evalCmp Ne(locals(setLocs parsed[0%nat]parsedValues)0)(W 0))eqn:Guard;cbn[bind]in Body;[discriminate|].
 cbn[heap setLocs setLoc]in Body.
 destruct(ld64(heap parsed)(tier0 67)(W 0))as[count|error]eqn:Count;cbn[bind]in Body;[|discriminate].
 destruct(bound(W 240)(words(heap parsed)(tier0 1)))eqn:Inside;cbn[bind]in Body;[|discriminate].
 destruct(invoke p(exec p k)resetName[](setHeap(setLoc parsed 0(hd(W 0)parsedValues))(set64(heap parsed)(tier0 1)(W 240)count)))as[[resetValues resetFinal]|error]eqn:Reset;cbn[bind]in Body;[|discriminate].
 injection Body as Signal Last;subst signal last;cbn[retVal]in Values;cbn[setLocs setLoc heap]in Final.
 exists k,parsedValues,parsed,count,resetValues,resetFinal;repeat split;assumption||reflexivity.
Qed.
End AguaLBuiltinPreludeExecution.
Print Assumptions AguaLBuiltinPreludeExecution.builtin_prelude_invoke.
