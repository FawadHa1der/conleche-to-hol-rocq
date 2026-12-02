(** The original reserved-name accessor reads the actual initialized pin
    vector, checks its fixed name range, and leaves all memory unchanged. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPinAt.
Definition pinAtBody:=
 Seq(Ite(Compare Eq(Ld64 128(Const(W 0)))(Const(W 0)))(Stop(Const(W 0)))Skip)
 (Seq(Ite(Compare Ule(Const(W 51))(Var 0))(Stop(Const(W 0)))Skip)
 (Return[Ld64 128(Binary BAdd(Const(W 1))(Var 0))])).
Definition exactPinAt:=FunDecl 1 1 pinAtBody.
Local Opaque U W add eqb readWord.
Theorem body_execution p k s signal final:
 step p k pinAtBody s=Ok(signal,final)->
 signal=Returned[readWord(heap s)(tier0 128)(add(W 1)(locals s 0))]/\
 final=s/\U(locals s 0)<51/\readWord(heap s)(tier0 128)(W 0)<>W 0.
Proof.
 intro Run;cbn[pinAtBody step evalC evalE evalCmp evalArgs evalBin bind]in Run.
 destruct(ld64(heap s)(tier0 128)(W 0))as[flag|error]eqn:Flag;cbn[bind evalCmp]in Run;[|discriminate].
 destruct(eqb flag(W 0))eqn:Initialized;cbn[step evalC evalE evalCmp evalArgs evalBin bind]in Run;[discriminate|].
 destruct(U(W 51)<=?U(locals s 0))eqn:Bound;cbn[step evalE evalArgs evalBin bind]in Run;[discriminate|].
 destruct(ld64(heap s)(tier0 128)(add(W 1)(locals s 0)))as[value|error]eqn:Read;cbn[bind]in Run;[|discriminate].
 injection Run as Signal Final;subst signal final.
 rewrite(front_id_ld64 _ _ _ _ Read);split;[reflexivity|split;[reflexivity|split]].
 - apply Z.leb_gt in Bound;exact Bound.
 - rewrite(front_id_ld64 _ _ _ _ Flag);intro Same;subst flag;rewrite eqb_refl in Initialized;discriminate.
Qed.
Theorem execution p fuel name index s values final:
 lookup p name=Some exactPinAt->invoke p(exec p fuel)name[index]s=Ok(values,final)->
 values=[readWord(heap s)(tier0 128)(add(W 1)index)]/\final=s/\
 U index<51/\readWord(heap s)(tier0 128)(W 0)<>W 0.
Proof.
 intros Lookup Run;destruct(@invoke_body p(exec p fuel)name exactPinAt[index]s values final Lookup Run)
 as[signal[last[Body[Values Final]]]].
 destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)pinAtBody(State(heap s)(localsInit[index]))=Ok(signal,last))in Body.
 destruct(body_execution p(exec p fuel)(State(heap s)(localsInit[index]))signal last Body)
 as[Signal[State[Bound Initialized]]].
 subst signal last final;cbn[retVal heap locals localsInit nth]in Values,Bound,Initialized.
 split;[exact Values|split;[destruct s;reflexivity|exact(conj Bound Initialized)]].
Qed.
End AguaLPinAt.
Print Assumptions AguaLPinAt.execution.
