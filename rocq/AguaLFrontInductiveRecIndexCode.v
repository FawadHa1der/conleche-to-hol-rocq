(** Exact original recursor-index validation: match each decoded type name,
    inspect its actual sort telescope, compare the sum, then continue. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecIndexCode.
Definition viRecIndexTest:=
 Ite(Compare Eq(Ld64 71(Binary BAdd(Var 4)(Var 7)))(Var 0))
 (Seq(Call[8%nat;9%nat]"pi_sort_tele_len"[Var 6;Ld64 71(Binary BAdd(Var 5)(Var 7))])
 (Ite(Compare Ne(Var 8)(Const(W 0)))
 (Ite(Compare Ne(Binary BAdd(Var 2)(Var 1))(Var 9))(Stop(Const(W 421)))Skip)Skip))Skip.
Definition viRecIndexBody:=
 Seq(Ite(Compare Ule(Var 3)(Var 7))(Return[Const(W 0)])Skip)
 (Seq viRecIndexTest
 (Seq(Call[10%nat]"vi_rec_idx"[Var 0;Var 1;Var 2;Var 3;Var 4;Var 5;Var 6;Binary BAdd(Var 7)(Const(W 1))])
 (Return[Const(W 0)]))).
Definition exactViRecIndex:=FunDecl 8 11 viRecIndexBody.
End AguaLFrontInductiveRecIndexCode.
