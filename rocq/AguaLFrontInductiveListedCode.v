(** Exact original constructor-ID traversal and flattened listed-name builder. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveListedCode.
Definition viIdsGoBody:=Seq(Ite(Compare Ule(Var 1)(Var 2))(Return[Const(W 0)])Skip)
 (Seq(Call[3%nat]"name_get"[Ld64 71(Binary BAdd(Var 0)(Var 2))])
 (Seq(Call[3%nat]"ifl_push"[Var 3])
 (Seq(Call[4%nat]"vi_ids_go"[Var 0;Var 1;Binary BAdd(Var 2)(Const(W 1))])(Return[Const(W 0)])))).
Definition exactViIdsGo:=FunDecl 3 5 viIdsGoBody.
Definition viListedGoBody:=Seq(Ite(Compare Ule(Var 1)(Var 2))(Return[Const(W 0)])Skip)
 (Seq(Assign 3(Binary BAdd(Var 0)(Binary BMul(Const(W 11))(Var 2))))
 (Seq(Call[4%nat]"vi_ids_go"[Ld64 70(Binary BAdd(Var 3)(Const(W 3)));Ld64 70(Binary BAdd(Var 3)(Const(W 4)));Const(W 0)])
 (Seq(Call[4%nat]"vi_listed_go"[Var 0;Var 1;Binary BAdd(Var 2)(Const(W 1))])(Return[Const(W 0)])))).
Definition exactViListedGo:=FunDecl 3 5 viListedGoBody.
Definition viListedBody:=Seq(Call[2%nat]"ifl_alloc"[Const(W 0)])
 (Seq(Call[3%nat]"vi_listed_go"[Var 0;Var 1;Const(W 0)])
 (Return[Var 2;Binary BSub(Binary BAdd(Ld64 71(Const(W 0)))(Const(W 1)))(Var 2)])).
Definition exactViListed:=FunDecl 2 4 viListedBody.
End AguaLFrontInductiveListedCode.
