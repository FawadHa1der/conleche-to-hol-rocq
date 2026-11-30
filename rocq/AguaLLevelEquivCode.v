(** Exact original lv_equiv, including the reverse comparison that is
    unreachable after a failed normalized structural test against zero. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL.
Import ListNotations X64Words AguaL.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelEquivCode.
Definition levelEquivReverse:=Seq(Call[4%nat]"lv_leq"[Const(W 10000);Var 3;Var 2;Const(W 4294967296)])(Return[Var 4]).
Definition levelEquivForward:=Seq(Call[4%nat]"lv_leq"[Const(W 10000);Var 2;Var 3;Const(W 4294967296)])
 (Seq(Ite(Compare Ne(Var 4)(Const(W 2)))(Return[Var 4])Skip)levelEquivReverse).
Definition levelEquivNormalized:=Seq(Call[4%nat]"lv_eq"[Var 2;Var 3])
 (Seq(Ite(Compare Ne(Var 4)(Const(W 0)))(Return[Const(W 2)])Skip)levelEquivForward).
Definition levelEquivRightSimplify:=Seq(Call[3%nat]"lv_simp"[Var 1])levelEquivNormalized.
Definition levelEquivLeftSimplify:=Seq(Call[2%nat]"lv_simp"[Var 0])levelEquivRightSimplify.
Definition levelEquivBody:=Seq(Call[4%nat]"lv_eq"[Var 0;Var 1])
 (Seq(Ite(Compare Ne(Var 4)(Const(W 0)))(Return[Const(W 2)])Skip)levelEquivLeftSimplify).
Definition exactLevelEquiv:=FunDecl 2 5 levelEquivBody.
End AguaLLevelEquivCode.
