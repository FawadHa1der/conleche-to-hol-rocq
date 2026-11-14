(** Read-only word-level result of the exact braced loop. The pure model
    records the same byte dispatch, quoted-string jump and modular depth. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontStrCloseCode AguaLFrontStrCloseValue
 AguaLFrontBracedCode AguaLFrontBracedLoop AguaLFrontBracedInvocation AguaLFrontBracedModelTotal.
Import ListNotations X64Words AguaL AguaLFrontStrCloseCode AguaLFrontStrCloseValue
 AguaLFrontBracedCode AguaLFrontBracedLoop AguaLFrontBracedInvocation AguaLFrontBracedModelTotal.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontBracedWordModel.
Fixpoint bracedWordFuel fuel m index depth:word:=match fuel with
 |O=>W 0|Datatypes.S fuel=>if U index<?U(len8 m 243)then
 let c:=W(UB(getD(B 0)(bytes m 243)(U index)))in
 if eqb c(W 34)then let ending:=strCloseValue m stringCloseClasses(add index(W 1))in
 if eqb ending(W 0)then W 0 else bracedWordFuel fuel m(add ending(W 1))depth else
 if eqb c(W 10)then W 0 else
 if eqb c(W 123)||eqb c(W 91)then bracedWordFuel fuel m(add index(W 1))(add depth(W 1))else
 if eqb c(W 125)||eqb c(W 93)then
 if eqb depth(W 0)then add index(W 1)else bracedWordFuel fuel m(add index(W 1))(sub depth(W 1))else
 bracedWordFuel fuel m(add index(W 1))depth
 else W 0 end.
Local Transparent bracedBodyModel bracedQuotedModel bracedPunctuationModel.
Local Opaque word byte U W eqb add sub strCloseValue.
Theorem braced_fuel_word fuel s q t:bracedFuel fuel s=Some(q,t) ->
 bracedOutput q=[bracedWordFuel fuel(heap s)(locals s 0%nat)(locals s 1%nat)].
Proof.
 revert s;induction fuel as[|fuel IH];intros s Run;[discriminate|].
 cbn[bracedFuel bracedWordFuel]in Run|-*.
 destruct(U(locals s 0%nat)<?U(len8(heap s)243));[|inversion Run;reflexivity].
 unfold bracedBodyModel,bracedQuotedModel,bracedPunctuationModel in Run;cbn[setLoc heap locals Nat.eqb]in Run.
 destruct(eqb(W(UB(getD(B 0)(bytes(heap s)243)(U(locals s 0%nat)))))(W 34)).
 - cbn[setLoc heap locals Nat.eqb]in Run;destruct(eqb(strCloseValue(heap s)stringCloseClasses(add(locals s 0%nat)(W 1)))(W 0));
   [inversion Run;reflexivity|exact(IH _ Run)].
 - cbn[setLoc heap locals Nat.eqb]in Run;destruct(eqb(W(UB(getD(B 0)(bytes(heap s)243)(U(locals s 0%nat)))))(W 10));[inversion Run;reflexivity|].
   destruct(eqb(W(UB(getD(B 0)(bytes(heap s)243)(U(locals s 0%nat)))))(W 123)||
    eqb(W(UB(getD(B 0)(bytes(heap s)243)(U(locals s 0%nat)))))(W 91));[exact(IH _ Run)|].
   destruct(eqb(W(UB(getD(B 0)(bytes(heap s)243)(U(locals s 0%nat)))))(W 125)||
    eqb(W(UB(getD(B 0)(bytes(heap s)243)(U(locals s 0%nat)))))(W 93));[|exact(IH _ Run)].
   destruct(eqb(locals s 1%nat)(W 0));[inversion Run;reflexivity|exact(IH _ Run)].
Qed.
Theorem braced_value_word m index depth:
 bracedValue m index depth=[bracedWordFuel(2+2*List.length(bytes m 243))m index depth].
Proof.
 destruct(braced_value_model m index depth)as[q[last[Run Value]]].
 rewrite Value;exact(braced_fuel_word _ _ _ _ Run).
Qed.
End AguaLFrontBracedWordModel.
Print Assumptions AguaLFrontBracedWordModel.braced_value_word.
