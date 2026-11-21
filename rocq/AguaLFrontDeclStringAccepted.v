(** Acceptance facts forced by the original safety and quotient string
    classifier. Escape rejection cannot produce any accepted code. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontDeclStringCode AguaLFrontHasEscapeCode AguaLFrontMatchTotal.
Import ListNotations X64Words AguaL AguaLFrontDeclStringCode AguaLFrontHasEscapeCode AguaLFrontMatchTotal.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclStringAccepted.
Local Opaque word byte U W eqb len8 add sub hasEscapeValue matchValue.
Theorem decl_string_safe_accepted m classes table index ending:
 declStringCodeValue m classes table index ending(W 54)=W 1->
 eqb(sub ending index)(W 4)=true/\negb(eqb(matchValue m table index(W 0)(W 4)(W 0))(W 0))=true.
Proof.
 unfold declStringCodeValue;change(eqb(W 54)(W 54))with true.
 destruct(U(len8 m 243)<?U index);[intro Impossible;vm_compute in Impossible;discriminate|].
 destruct(negb(eqb(hasEscapeValue m classes index ending)(W 0)));[intro Impossible;vm_compute in Impossible;discriminate|].
 destruct(eqb(sub ending index)(W 4))eqn:Size;[|intro Impossible;vm_compute in Impossible;discriminate].
 destruct(negb(eqb(matchValue m table index(W 0)(W 4)(W 0))(W 0)))eqn:Match;[auto|intro Impossible;vm_compute in Impossible;discriminate].
Qed.
Definition QuotientStringMatch m table index ending code:=
 (code=W 1/\eqb(sub ending index)(W 4)=true/\negb(eqb(matchValue m table index(W 4)(W 4)(W 0))(W 0))=true)\/
 (code=W 2/\eqb(sub ending index)(W 4)=true/\negb(eqb(matchValue m table index(W 8)(W 4)(W 0))(W 0))=true)\/
 (code=W 3/\eqb(sub ending index)(W 4)=true/\negb(eqb(matchValue m table index(W 12)(W 4)(W 0))(W 0))=true)\/
 (code=W 4/\eqb(sub ending index)(W 3)=true/\negb(eqb(matchValue m table index(W 16)(W 3)(W 0))(W 0))=true).
Theorem decl_string_quotient_accepted m classes table index ending code:
 declStringCodeValue m classes table index ending(W 28)=code->1<=U code<=4->
 QuotientStringMatch m table index ending code.
Proof.
 unfold declStringCodeValue;change(eqb(W 28)(W 54))with false.
 repeat match goal with|-context[if ?test then _ else _]=>destruct test eqn:? end;
 intros Value Bound;subst code;
 try(change(U(W 0))with 0 in Bound;lia);
 try(change(U(W 5))with 5 in Bound;lia).
 all:unfold QuotientStringMatch;auto 8.
Qed.
End AguaLFrontDeclStringAccepted.
Print Assumptions AguaLFrontDeclStringAccepted.decl_string_quotient_accepted.
