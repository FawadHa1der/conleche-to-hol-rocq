(** Complete actual binder-info scanner: opening quote, ordered literal
    alternatives and failure, with the complete caller state restored. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLFrontMatchCode
 AguaLFrontBinderCode AguaLFrontBinderChoices.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLFrontMatchCode
 AguaLFrontBinderCode AguaLFrontBinderChoices.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontBinderExecution.
Local Opaque word byte U W B UB add eqb.
Theorem binder_body p fuel name s q t :lookup p name=Some(exactMatch wordLiteralBytes) ->
 step p(exec p fuel)(binderBody name)s=Ok(q,t) ->
 q=Returned[binderValue(heap s)(locals s 0%nat)] /\ heap t=heap s.
Proof.
 intros Lookup Run;unfold binderBody,binderGuard in Run;cbn[step evalC evalCmp evalE bind]in Run.
 unfold binderValue;destruct(U(locals s 0%nat)<?U(len8(heap s)243));cbn[bind]in Run.
 - unfold ld8,mapResult,checked in Run.
   destruct(getZ(bytes(heap s)243)(U(locals s 0%nat)))as[value|error]eqn:Read;cbn[bind]in Run;[|discriminate].
   unfold getD;rewrite Read;destruct(eqb(W(UB value))(W 34));cbn[bind]in Run.
   + destruct(step p(exec p fuel)(binderTries name binderCases)s)as[[r u]|error]eqn:Tries;cbn[bind]in Run;[|discriminate].
     destruct(binder_tries p fuel name binderCases s r u Lookup Tries)as[Signal Heap];subst r.
     inversion Run;subst;split;[reflexivity|exact Heap].
   + cbn[step evalArgs evalE bind]in Run;inversion Run;subst;split;reflexivity.
 - cbn[step evalArgs evalE bind]in Run;inversion Run;subst;split;reflexivity.
Qed.
Theorem binder_invoke p fuel name matchName s index values final :
 lookup p name=Some(exactBinder matchName) ->lookup p matchName=Some(exactMatch wordLiteralBytes) ->
 invoke p(exec p fuel)name[index]s=Ok(values,final) ->values=[binderValue(heap s)index] /\ final=s.
Proof.
 intros Lookup Match Run;apply invoke_body with(fd:=exactBinder matchName)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Values Final]]]];destruct fuel;[discriminate|].
 change(step p(exec p fuel)(binderBody matchName)(State(heap s)(localsInit[index]))=Ok(signal,last))in Body.
 destruct(binder_body p fuel matchName(State(heap s)(localsInit[index]))signal last Match Body)as[Signal Memory].
 subst signal;cbn[retVal]in Values;subst values final;split;[reflexivity|].
 rewrite Memory;destruct s;reflexivity.
Qed.
End AguaLFrontBinderExecution.
Print Assumptions AguaLFrontBinderExecution.binder_invoke.
