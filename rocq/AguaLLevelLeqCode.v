(** Exact original comparison head and rest dispatch. Named tails retain
    every source branch, including the branches excluded by a zero right node. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelLeqCode.
Definition levelRestIMax:=Seq(Call[10%nat]"lv_imax"[Var 0;Var 1;Var 2;Var 3])(Return[Var 10]).
Definition levelRestEqIMaxBranch:=Seq(Call[10%nat]"lv_eq"[Var 5;Var 8])
 (Ite(Compare Ne(Var 10)(Const(W 0)))(Seq(Call[10%nat]"lv_eq"[Var 6;Var 9])(Ite(Compare Ne(Var 10)(Const(W 0)))(Return[Const(W 2)])Skip))Skip).
Definition levelRestEqIMax:=Seq(Ite(CAnd(Compare Eq(Var 4)(Const(W 3)))(CAnd(Compare Eq(Var 7)(Const(W 3)))(Compare Ule(Const(W 4294967296))(Var 3))))levelRestEqIMaxBranch Skip)levelRestIMax.
Definition levelRestRightMaxBranch:=Seq(Call[10%nat]"lv_leq"[Var 0;Var 1;Var 8;Var 3])
 (Seq(Ite(Compare Ne(Var 10)(Const(W 1)))(Return[Var 10])Skip)(Seq(Call[10%nat]"lv_leq"[Var 0;Var 1;Var 9;Var 3])(Return[Var 10]))).
Definition levelRestRightMax:=Seq(Ite(CAnd(Compare Eq(Var 7)(Const(W 2)))(COr(Compare Eq(Var 4)(Const(W 4)))(Compare Eq(Var 4)(Const(W 0)))))levelRestRightMaxBranch Skip)levelRestEqIMax.
Definition levelRestLeftMaxSecond:=Seq(Call[10%nat]"lv_leq"[Var 0;Var 6;Var 2;Var 3])(Return[Var 10]).
Definition levelRestLeftMaxBranch:=Seq(Call[10%nat]"lv_leq"[Var 0;Var 5;Var 2;Var 3])
 (Seq(Ite(Compare Ne(Var 10)(Const(W 2)))(Return[Var 10])Skip)levelRestLeftMaxSecond).
Definition levelRestLeftMax:=Seq(Ite(Compare Eq(Var 4)(Const(W 2)))levelRestLeftMaxBranch Skip)levelRestRightMax.
Definition levelRestRightSuccBranch:=Seq(Call[10%nat]"lv_leq"[Var 0;Var 1;Var 8;Binary BAdd(Var 3)(Const(W 1))])(Return[Var 10]).
Definition levelRestRightSucc:=Seq(Ite(Compare Eq(Var 7)(Const(W 1)))levelRestRightSuccBranch Skip)levelRestLeftMax.
Definition levelRestLeftSuccBranch:=Seq(Call[10%nat]"lv_leq"[Var 0;Var 5;Var 2;Binary BSub(Var 3)(Const(W 1))])(Return[Var 10]).
Definition levelRestLeftSucc:=Seq(Ite(Compare Eq(Var 4)(Const(W 1)))levelRestLeftSuccBranch Skip)levelRestRightSucc.
Definition levelRestZeroParamBranch:=Seq(Ite(Compare Ule(Const(W 4294967296))(Var 3))(Return[Const(W 2)])Skip)(Return[Const(W 1)]).
Definition levelRestZeroParam:=Seq(Ite(CAnd(Compare Eq(Var 4)(Const(W 0)))(Compare Eq(Var 7)(Const(W 4))))levelRestZeroParamBranch Skip)levelRestLeftSucc.
Definition levelRestParamZero:=Seq(Ite(CAnd(Compare Eq(Var 4)(Const(W 4)))(Compare Eq(Var 7)(Const(W 0))))(Return[Const(W 1)])Skip)levelRestZeroParam.
Definition levelRestParamsBranch:=Seq(Ite(CAnd(Compare Eq(Var 5)(Var 8))(Compare Ule(Const(W 4294967296))(Var 3)))(Return[Const(W 2)])Skip)(Return[Const(W 1)]).
Definition levelRestParams:=Seq(Ite(CAnd(Compare Eq(Var 4)(Const(W 4)))(Compare Eq(Var 7)(Const(W 4))))levelRestParamsBranch Skip)levelRestParamZero.
Definition levelRestRightNode:=Seq(Call[7%nat;8%nat;9%nat]"lv_node"[Var 2])levelRestParams.
Definition levelRestBody:=Seq(Call[4%nat;5%nat;6%nat]"lv_node"[Var 1])levelRestRightNode.
Definition exactLevelRest:=FunDecl 4 11 levelRestBody.
Definition levelLeqRest:=Seq(Call[10%nat]"lv_rest"[Binary BSub(Var 0)(Const(W 1));Var 1;Var 2;Var 3])(Return[Var 10]).
Definition levelLeqRightNode:=Seq(Call[7%nat;8%nat;9%nat]"lv_node"[Var 2])
 (Seq(Ite(CAnd(Compare Eq(Var 7)(Const(W 0)))(Compare Ult(Var 3)(Const(W 4294967296))))(Return[Const(W 1)])Skip)levelLeqRest).
Definition levelLeqLeftNode:=Seq(Call[4%nat;5%nat;6%nat]"lv_node"[Var 1])
 (Seq(Ite(CAnd(Compare Eq(Var 4)(Const(W 0)))(Compare Ule(Const(W 4294967296))(Var 3)))(Return[Const(W 2)])Skip)levelLeqRightNode).
Definition levelLeqBody:=Seq(Ite(Compare Eq(Var 0)(Const(W 0)))(Return[Const(W 0)])Skip)levelLeqLeftNode.
Definition exactLevelLeq:=FunDecl 4 11 levelLeqBody.
End AguaLLevelLeqCode.
