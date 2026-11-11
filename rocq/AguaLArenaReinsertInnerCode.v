(** Exact kinnerL source, with its original pick/probe/place sequence. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaReinsertPickCode
  AguaLArenaReinsertProbeCode AguaLArenaReinsertPlaceCode.
Import X64Words AguaL AguaLArenaReinsertPickCode AguaLArenaReinsertProbeCode AguaLArenaReinsertPlaceCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaReinsertInnerCode.
Definition innerBody sa kind := Seq (pickBody sa kind) (Seq (reinsertProbeLoop sa) (reinsertPlace sa)).
Definition innerLoop sa kind := While (Compare Ule (Const (W 9223372036854775808)) (Var 9)) (innerBody sa kind).
End AguaLArenaReinsertInnerCode.
