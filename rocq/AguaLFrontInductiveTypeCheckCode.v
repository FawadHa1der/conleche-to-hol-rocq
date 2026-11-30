(** Original unsafe-type rejection and common-parameter validation loops. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveTypeCheckCode.
Definition viUnsafeBody:=
 Seq(Ite(Compare Ule(Var 1)(Var 2))(Return[Const(W 0)])Skip)
 (Seq(Ite(Compare Ne(Ld64 70(Binary BAdd(Binary BAdd(Var 0)(Binary BMul(Const(W 11))(Var 2)))(Const(W 7))))(Const(W 0)))
  (Stop(Const(W 110)))Skip)
 (Seq(Call[3%nat]"vi_unsafe"[Var 0;Var 1;Binary BAdd(Var 2)(Const(W 1))])(Return[Const(W 0)]))).
Definition exactViUnsafe:=FunDecl 3 4 viUnsafeBody.
Definition viNpGoBody:=
 Seq(Ite(Compare Ule(Var 1)(Var 3))(Return[Const(W 0)])Skip)
 (Seq(Ite(Compare Ne(Ld64 70(Binary BAdd(Binary BAdd(Var 0)(Binary BMul(Const(W 11))(Var 3)))(Const(W 10))))(Var 2))
  (Stop(Const(W 42)))Skip)
 (Seq(Call[4%nat]"vi_np_go"[Var 0;Var 1;Var 2;Binary BAdd(Var 3)(Const(W 1))])(Return[Const(W 0)]))).
Definition exactViNpGo:=FunDecl 4 5 viNpGoBody.
Definition viNparamsBody:=
 Seq(Ite(Compare Eq(Var 1)(Const(W 0)))(Return[Const(W 0)])Skip)
 (Seq(Assign 2(Ld64 70(Binary BAdd(Var 0)(Const(W 10)))))
 (Seq(Call[3%nat]"vi_np_go"[Var 0;Var 1;Var 2;Const(W 0)])(Return[Var 2]))).
Definition exactViNparams:=FunDecl 2 4 viNparamsBody.
End AguaLFrontInductiveTypeCheckCode.
