(** Exact front_init source sequence, before compiler optimization. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL.
Import ListNotations X64Words AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInitCode.
Definition frontInitBound := Compare Ule (Const (W 4294967296)) (Var 0).
Definition frontInitGuard := Ite frontInitBound (Stop (Const (W 0))) Skip.
Definition frontInitBody anonName zeroName namePut levelPut :=
  Seq (Call [0%nat] anonName [])
  (Seq frontInitGuard
  (Seq (Call [1%nat] namePut [Const (W 0);Var 0])
  (Seq (Call [0%nat] zeroName [])
  (Seq frontInitGuard
  (Seq (Call [1%nat] levelPut [Const (W 0);Var 0]) (Return [Const (W 0)])))))).
Definition exactFrontInit anonName zeroName namePut levelPut :=
  FunDecl 0 2 (frontInitBody anonName zeroName namePut levelPut).
End AguaLFrontInitCode.
