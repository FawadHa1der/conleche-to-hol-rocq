(** Exact original final validator sequence: derive fuel, order constructors,
    compute expected-K, then validate the selected recursors. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL.
Import ListNotations X64Words AguaL.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveTailCode.
Definition viTailAfterK:=Seq(Call[14%nat]"vi_recs"[Var 0;Var 1;Var 4;Var 5;Var 6;Var 3;Var 13;Var 7;Var 8;Var 11])(Return[Var 12]).
Definition viTailAfterOrder:=Seq(Call[13%nat]"vi_k_expected"[Var 0;Var 1;Var 8;Var 12;Var 11])viTailAfterK.
Definition viTailAfterFuel:=Seq(Call[12%nat]"vi_order"[Var 0;Var 1;Var 7;Var 9;Var 10;Var 2;Var 3;Var 11;Var 6])viTailAfterOrder.
Definition viTailBody:=Seq(Call[11%nat]"store_fuel"[])viTailAfterFuel.
Definition exactViTail:=FunDecl 11 15 viTailBody.
End AguaLFrontInductiveTailCode.
