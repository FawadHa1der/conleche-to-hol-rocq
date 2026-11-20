(** Exact trailing-comma and required-field tests in all nine validators. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontDeclCode AguaLFrontDeclRead.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontDeclCode AguaLFrontDeclRead.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclClose.
Definition declCloseValue required s:=
 if negb(eqb(locals s 1%nat)(W 0))&&negb(eqb(locals s 2%nat)(W 0))then W 0 else
 if negb(eqb(evalBin BAnd(locals s 2%nat)(W required))(W required))then W 0 else add(locals s 4%nat)(W 1).
Local Opaque word byte U W B UB add eqb evalBin.
Theorem decl_close p call required s:
 step p call(declClose required)s=Ok(Returned[declCloseValue required s],s).
Proof.
 unfold declClose,declCloseValue;cbn[step evalC evalE evalCmp bind];
 destruct(negb(eqb(locals s 1%nat)(W 0))),(negb(eqb(locals s 2%nat)(W 0)));
 cbn[andb bind];try rewrite decl_fail;cbn[bind];try reflexivity.
 all:cbn[step evalC evalE evalCmp bind];
 destruct(negb(eqb(evalBin BAnd(locals s 2%nat)(W required))(W required)));
 cbn[bind];try rewrite decl_fail;cbn[step evalArgs evalE bind];reflexivity.
Qed.
End AguaLFrontDeclClose.
Print Assumptions AguaLFrontDeclClose.decl_close.
