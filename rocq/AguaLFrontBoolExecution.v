(** Complete actual scan_bool invocation through the real bounded matcher.
    False is a successful Boolean result, distinct from scan failure. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLFrontMatchCode AguaLFrontMatchTotal AguaLFrontBoolCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLFrontMatchCode AguaLFrontMatchTotal AguaLFrontBoolCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontBoolExecution.
Local Opaque word byte U W B UB add eqb matchValue.
Theorem bool_body p fuel name s q t :lookup p name=Some(exactMatch boolLiteralBytes) ->
 step p(exec p fuel)(boolBody name)s=Ok(q,t) ->q=Returned(boolValue(heap s)(locals s 0%nat)) /\ heap t=heap s.
Proof.
 intros Lookup Run;unfold boolBody in Run;cbn[step evalArgs evalE bind]in Run.
 destruct(invoke p(exec p fuel)name[locals s 0%nat;W 0;W 4]s)as[[values after]|error]eqn:First;
 cbn[bind]in Run;[|discriminate].
 destruct(match_result p fuel name boolLiteralBytes s(locals s 0%nat)(W 0)(W 4)values after Lookup First)as[Values Same].
 subst values after;cbn[step evalC evalCmp evalArgs evalE evalBin bind setLocs setLoc locals heap Nat.eqb hd tl]in Run.
 unfold boolValue;destruct(negb(eqb(matchValue(heap s)boolLiteralBytes(locals s 0%nat)(W 0)(W 4)(W 0))(W 0)))eqn:TrueMatch;
 cbn[step evalArgs evalE evalBin bind setLoc locals Nat.eqb]in Run.
 - inversion Run;subst;split;reflexivity.
 - set(after:=setLoc s 1(matchValue(heap s)boolLiteralBytes(locals s 0%nat)(W 0)(W 4)(W 0)))in *.
   destruct(invoke p(exec p fuel)name[locals s 0%nat;W 4;W 5]after)as[[values final]|error]eqn:Second;
   cbn[bind]in Run;[|discriminate].
   destruct(match_result p fuel name boolLiteralBytes after(locals s 0%nat)(W 4)(W 5)values final Lookup Second)as[Values Same].
   subst values final;unfold after in *;cbn[heap setLocs setLoc locals hd tl Nat.eqb]in Run.
   cbn[step evalC evalCmp evalArgs evalE evalBin bind setLoc locals Nat.eqb]in Run.
   destruct(negb(eqb(matchValue(heap s)boolLiteralBytes(locals s 0%nat)(W 4)(W 5)(W 0))(W 0)));
   cbn[step evalArgs evalE evalBin bind setLoc locals Nat.eqb]in Run;
   inversion Run;subst;split;reflexivity.
Qed.
Theorem bool_invoke p fuel name matchName s index values final :
 lookup p name=Some(exactBool matchName) ->lookup p matchName=Some(exactMatch boolLiteralBytes) ->
 invoke p(exec p fuel)name[index]s=Ok(values,final) ->values=boolValue(heap s)index /\ final=s.
Proof.
 intros Lookup Match Run;apply invoke_body with(fd:=exactBool matchName)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Values Final]]]];destruct fuel;[discriminate|].
 change(step p(exec p fuel)(boolBody matchName)(State(heap s)(localsInit[index]))=Ok(signal,last))in Body.
 destruct(bool_body p fuel matchName(State(heap s)(localsInit[index]))signal last Match Body)as[Signal Memory].
 subst signal;cbn[retVal]in Values;subst values final;split;[reflexivity|].
 rewrite Memory;destruct s;reflexivity.
Qed.
End AguaLFrontBoolExecution.
Print Assumptions AguaLFrontBoolExecution.bool_invoke.
