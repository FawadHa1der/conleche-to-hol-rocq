(** Exact krehashS/krehashL source for the two deferred-entry ranges. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaGrowPlaceCode AguaLArenaReinsertInnerCode.
Import X64Words X64CompilerBin AguaL AguaLArenaGrowPlaceCode AguaLArenaReinsertInnerCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaRehashCode.
Definition rehashLoad sa := Assign 9 (Ld64T sa (Var 0) (growSlotAddress 3)).
Definition rehashSlotCode sa kind := Seq (rehashLoad sa) (innerLoop sa kind).
Definition rehashBody sa kind := Seq (rehashSlotCode sa kind) (Assign 3 (Binary BAdd (Var 3) (Const (W 1)))).
Definition rehashLoop sa kind upper := While (Compare Ult (Var 3) (Var upper)) (rehashBody sa kind).
Definition RangeEnd upper := upper=19%nat \/ upper=21%nat.
End AguaLArenaRehashCode.
