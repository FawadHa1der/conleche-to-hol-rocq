(** Actual ls_push metadata scan: checked tagged-pool reads followed by the
    original inline level hasParam reader and bitwise OR accumulation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLMapSource AguaLMapState
 AguaLArenaPairColumnCode AguaLArenaLevelColumnCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLMapSource AguaLMapState
 AguaLArenaPairColumnCode AguaLArenaLevelColumnCode.
Unset Implicit Arguments.
Module AguaLArenaUniverseListReadCode.
Definition universeListColumnLocal n:=swapLocal 7 9(swapLocal 6 10(swapLocal 6 8(swapLocal 5 13(swapLocal 1 11 n)))).
Theorem universe_list_column_injective:Injective universeListColumnLocal.
Proof.
 intros x y E;unfold universeListColumnLocal in E.
 apply(swap_local_injective 7 9 ltac:(discriminate))in E.
 apply(swap_local_injective 6 10 ltac:(discriminate))in E.
 apply(swap_local_injective 6 8 ltac:(discriminate))in E.
 apply(swap_local_injective 5 13 ltac:(discriminate))in E.
 exact(swap_local_injective 1 11 ltac:(discriminate) x y E).
Qed.
Definition universeListColumnRead table:=mapS universeListColumnLocal(levelColumnRead table).
Definition universeListReadStep table:=Seq
 (Assign 11(Ld64T 0(Binary BShr(Binary BAdd(Var 1)(Var 12))(Const(W 40)))
  (Binary BAnd(Binary BAdd(Var 1)(Var 12))(Const(W 1099511627775)))))
 (Seq(universeListColumnRead table)
  (Seq(Assign 7(Binary BOr(Var 7)(Var 13)))(Assign 12(Binary BAdd(Var 12)(Const(W 1)))))).
Definition universeListReadLoop table:=While(Compare Ult(Var 12)(Var 2))(universeListReadStep table).
Definition universeListReadPrefix table:=Seq(Assign 7(Const(W 0)))
 (Seq(Assign 12(Const(W 0)))(universeListReadLoop table)).
End AguaLArenaUniverseListReadCode.
Print Assumptions AguaLArenaUniverseListReadCode.universe_list_column_injective.
