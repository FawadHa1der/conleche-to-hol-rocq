(** Exact original recursive universe-level simplification routine. The
    named tails expose its real calls, including both imax zero shortcuts. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL.
Import ListNotations X64Words AguaL.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelSimplifyCode.
Definition levelSimplifyAllocateIMax:=Seq(Call[4%nat]"lh_mk"[Const(W 3);Var 4;Var 5])(Return[Var 4]).
Definition levelSimplifyCombine:=Seq(Call[4%nat]"lv_comb"[Var 4;Var 5])(Return[Var 4]).
Definition levelSimplifyRightNode:=
 Seq(Call[6%nat;7%nat;8%nat]"lv_node"[Var 5])
 (Seq(Ite(Compare Eq(Var 6)(Const(W 0)))(Return[Var 5])Skip)
 (Seq(Ite(Compare Eq(Var 6)(Const(W 1)))levelSimplifyCombine Skip)levelSimplifyAllocateIMax)).
Definition levelSimplifyLeftSuccessor:=
 Seq(Call[6%nat;7%nat;8%nat]"lv_node"[Var 7])
 (Ite(Compare Eq(Var 6)(Const(W 0)))(Return[Var 5])Skip).
Definition levelSimplifyIMax:=
 Seq(Call[6%nat;7%nat;8%nat]"lv_node"[Var 4])
 (Seq(Ite(Compare Eq(Var 6)(Const(W 0)))(Return[Var 5])Skip)
 (Seq(Ite(Compare Eq(Var 6)(Const(W 1)))levelSimplifyLeftSuccessor Skip)levelSimplifyRightNode)).
Definition levelSimplifyRight:=
 Seq(Call[5%nat]"lv_simp"[Var 3])
 (Seq(Ite(Compare Eq(Var 1)(Const(W 2)))levelSimplifyCombine Skip)levelSimplifyIMax).
Definition levelSimplifySuccessor:=Seq(Call[4%nat]"lh_mk"[Const(W 1);Var 4;Const(W 0)])(Return[Var 4]).
Definition levelSimplifyRecurse:=
 Seq(Call[4%nat]"lv_simp"[Var 2])
 (Seq(Ite(Compare Eq(Var 1)(Const(W 1)))levelSimplifySuccessor Skip)levelSimplifyRight).
Definition levelSimplifyBody:=
 Seq(Call[1%nat;2%nat;3%nat]"lv_node"[Var 0])
 (Seq(Ite(COr(Compare Eq(Var 1)(Const(W 0)))(Compare Eq(Var 1)(Const(W 4))))(Return[Var 0])Skip)levelSimplifyRecurse).
Definition exactLevelSimplify:=FunDecl 1 9 levelSimplifyBody.
End AguaLLevelSimplifyCode.
