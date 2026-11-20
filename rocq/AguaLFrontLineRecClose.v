(** Exact six-word closing result for line_rec, preserving all five original
    index/payload-kind compatibility guards and trailing-comma rejection. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontLineRecCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontLineRecCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLineRecClose.
Definition lineRecCloseValue s:=
 if negb(eqb(locals s 1%nat)(W 0))&&(negb(eqb(locals s 2%nat)(W 0))||negb(eqb(locals s 3%nat)(W 0)))
 then lineRecError else
 if(eqb(locals s 3%nat)(W 1)&&eqb(locals s 2%nat)(W 1))||
   ((eqb(locals s 3%nat)(W 2)&&eqb(locals s 2%nat)(W 2))||
   ((eqb(locals s 3%nat)(W 3)&&eqb(locals s 2%nat)(W 3))||
   ((eqb(locals s 3%nat)(W 4)&&eqb(locals s 2%nat)(W 0))||
    (eqb(locals s 3%nat)(W 5)&&eqb(locals s 2%nat)(W 0)))))
 then[add(locals s 10%nat)(W 1);locals s 4%nat;locals s 5%nat;locals s 6%nat;locals s 7%nat;locals s 8%nat]
 else lineRecError.
Local Opaque word U W eqb add.
Theorem line_rec_fail p call s:step p call lineRecFail s=Ok(Returned lineRecError,s).
Proof. reflexivity. Qed.
Theorem line_rec_close p call s:step p call lineRecClose s=Ok(Returned(lineRecCloseValue s),s).
Proof.
 unfold lineRecClose,lineRecCloseValue,lineRecFail,lineRecError;cbn[step evalC evalE evalCmp evalArgs evalBin bind].
 repeat match goal with|-context[eqb ?a ?b]=>let Test:=fresh "Test"in destruct(eqb a b)eqn:Test;
 cbn[negb andb orb bind step evalC evalE evalCmp evalArgs evalBin];try reflexivity;try congruence end.
all:congruence.
Qed.
End AguaLFrontLineRecClose.
Print Assumptions AguaLFrontLineRecClose.line_rec_close.
