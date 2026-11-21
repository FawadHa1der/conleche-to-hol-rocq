(** Exact original seven-word permanent constructor installation. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCtorInstallCode.
Definition indCtorTail:=Seq(St64 68(Binary BAdd(Var 1)(Const(W 5)))(Ld64 70(Binary BAdd(Var 0)(Const(W 5)))))
 (Seq(St64 68(Binary BAdd(Var 1)(Const(W 6)))(Ld64 70(Binary BAdd(Var 0)(Const(W 4)))))(Return[Var 1])).
Definition indCtorBody:=Seq(Call[1%nat]"dind_alloc"[Const(W 7)])
 (Seq(St64 68(Var 1)(Const(W 4)))
 (Seq(Call[2%nat]"ind_cv"[Binary BAdd(Var 1)(Const(W 1));Ld64 70(Var 0);
 Ld64 70(Binary BAdd(Var 0)(Const(W 1)));Ld64 70(Binary BAdd(Var 0)(Const(W 2)))])indCtorTail)).
Definition exactIndCtor:=FunDecl 1 3 indCtorBody.
Definition indCtorTagged allocated values:=let ready:=setLocs allocated[1%nat]values in
 setHeap ready(set64(heap ready)(tier0 68)(locals ready 1)(W 4)).
End AguaLFrontInductiveCtorInstallCode.
