(** Exact actual let-node builder, preserving all three source expression
    reads and the actual constructor invocation. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL.
Import ListNotations X64Words AguaL.
Unset Implicit Arguments.
Module AguaLFrontNodeLetCode.
Definition nodeLetBody getName mkName:=
 Seq(Call[3%nat]getName[Var 0])
 (Seq(Call[4%nat]getName[Var 1])
 (Seq(Call[5%nat]getName[Var 2])
 (Seq(Call[6%nat]mkName[Var 3;Var 4;Var 5])(Return[Var 6])))).
Definition exactNodeLet getName mkName:=FunDecl 3 7(nodeLetBody getName mkName).
End AguaLFrontNodeLetCode.
