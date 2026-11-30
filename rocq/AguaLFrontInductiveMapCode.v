(** Exact original name/expression map construction, including the real
    list allocator, per-record getter, append and recursive scan. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveMapCode.
Definition viMapCell:=Ld64 70(Binary BAdd(Binary BAdd(Var 0)(Binary BMul(Var 2)(Var 5)))(Var 3)).
Definition viMapGet:=Ite(Compare Eq(Var 4)(Const(W 0)))(Call[6%nat]"name_get"[viMapCell])(Call[6%nat]"expr_get"[viMapCell]).
Definition viMapGoBody:=
 Seq(Ite(Compare Ule(Var 1)(Var 5))(Return[Const(W 0)])Skip)
 (Seq viMapGet(Seq(Call[6%nat]"ifl_push"[Var 6])
 (Seq(Call[7%nat]"vi_map_go"[Var 0;Var 1;Var 2;Var 3;Var 4;Binary BAdd(Var 5)(Const(W 1))])(Return[Const(W 0)])))).
Definition exactViMapGo:=FunDecl 6 8 viMapGoBody.
Definition viMapBody:=Seq(Call[5%nat]"ifl_alloc"[Const(W 0)])
 (Seq(Call[6%nat]"vi_map_go"[Var 0;Var 1;Var 2;Var 3;Var 4;Const(W 0)])(Return[Var 5;Var 1])).
Definition exactViMap:=FunDecl 5 7 viMapBody.
Definition viMapGetter(expressions:bool):=if expressions then "expr_get" else "name_get".
Definition viMapKind(expressions:bool):=if expressions then W 1 else W 0.
Definition viMapArgs base count stride offset expressions start:=
 [base;W(Z.of_nat count);stride;offset;viMapKind expressions;W(Z.of_nat start)].
End AguaLFrontInductiveMapCode.
