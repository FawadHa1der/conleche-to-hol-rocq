(** Exact original inductive member dispatcher, retaining every scalar,
    optional, natural-list and nested object-list call and checked write. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveMemberCode.
Definition indMemberTail:=
 Seq(Ite(COr(Compare Eq(Var 5)(Const(W 1)))(Compare Eq(Var 5)(Const(W 6))))
 (Seq(Call[8%nat]"ind_num"[Var 0;Var 1;Var 2;Var 4;Var 5;Var 6])(Return[Var 8]))Skip)
 (Seq(Ite(COr(Compare Eq(Var 5)(Const(W 2)))(Compare Eq(Var 5)(Const(W 8))))
 (Seq(Call[8%nat]"ind_bool"[Var 0;Var 1;Var 4;Var 5;Var 6])(Return[Var 8]))Skip)
 (Seq(Ite(COr(Compare Eq(Var 5)(Const(W 3)))(COr(Compare Eq(Var 5)(Const(W 4)))(Compare Eq(Var 5)(Const(W 5)))))
 (Seq(Call[8%nat]"ind_nlist"[Var 0;Var 1;Var 4;Var 5;Var 6])(Return[Var 8]))Skip)
 (Seq(Ite(Compare Eq(Var 5)(Const(W 7)))
 (Seq(Ite(Compare Ule(Var 4)(Var 2))(Stop(Const(W 0)))Skip)
 (Seq(Call[10%nat;11%nat;8%nat]"ind_list"[Var 4;Var 7])
 (Seq(Call[9%nat]"fld_put"[Var 0;Var 1;Var 6;Var 10])
 (Seq(Call[9%nat]"fld_put"[Var 0;Var 1;Binary BAdd(Var 6)(Const(W 1));Var 11])(Return[Var 8])))))Skip)
 (Stop(Const(W 0)))))).
Definition indMemberBody:=Seq(Call[5%nat;6%nat;7%nat]"ind_slot"[Var 0;Var 3])indMemberTail.
Definition exactIndMember:=FunDecl 5 12 indMemberBody.
End AguaLFrontInductiveMemberCode.
