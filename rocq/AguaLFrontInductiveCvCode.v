(** Exact original four-word constant-value installation, retaining the real
    name/type getters and shared parameter allocator in source order. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCvCode.
Definition indCvStores:=
 Seq(St64 68(Var 0)(Var 4))
 (Seq(St64 68(Binary BAdd(Var 0)(Const(W 1)))(Binary BAdd(Var 6)(Const(W 1))))
 (Seq(St64 68(Binary BAdd(Var 0)(Const(W 2)))(Var 7))
 (Seq(St64 68(Binary BAdd(Var 0)(Const(W 3)))(Var 5))(Return[Const(W 0)])))).
Definition indCvBody nameGet exprGet paramPut:=
 Seq(Call[4%nat]nameGet[Var 1])
 (Seq(Call[5%nat]exprGet[Var 3])
 (Seq(Call[6%nat;7%nat]paramPut[Var 2])indCvStores)).
Definition exactIndCv nameGet exprGet paramPut:=FunDecl 4 8(indCvBody nameGet exprGet paramPut).
End AguaLFrontInductiveCvCode.
