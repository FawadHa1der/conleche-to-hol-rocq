(** Exact original single-parameter level substitution. Replacement and
    all newly constructed nodes remain in the checked temporary arena. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL.
Import ListNotations X64Words AguaL.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelSubstCode.
Definition levelSubstParameter:=Seq(Ite(Compare Eq(Var 4)(Var 1))(Return[Var 2])Skip)(Return[Var 0]).
Definition levelSubstAllocate:=Seq(Call[6%nat]"lh_mk"[Var 3;Var 6;Var 7])(Return[Var 6]).
Definition levelSubstSecond:=Seq(Call[7%nat]"lv_subst"[Var 5;Var 1;Var 2])levelSubstAllocate.
Definition levelSubstSuccessor:=Seq(Call[6%nat]"lh_mk"[Const(W 1);Var 6;Const(W 0)])(Return[Var 6]).
Definition levelSubstFirst:=Seq(Call[6%nat]"lv_subst"[Var 4;Var 1;Var 2])
 (Seq(Ite(Compare Eq(Var 3)(Const(W 1)))levelSubstSuccessor Skip)levelSubstSecond).
Definition levelSubstBody:=Seq(Call[3%nat;4%nat;5%nat]"lv_node"[Var 0])
 (Seq(Ite(Compare Eq(Var 3)(Const(W 0)))(Return[Var 0])Skip)
 (Seq(Ite(Compare Eq(Var 3)(Const(W 4)))levelSubstParameter Skip)levelSubstFirst)).
Definition exactLevelSubst:=FunDecl 3 8 levelSubstBody.
End AguaLLevelSubstCode.
