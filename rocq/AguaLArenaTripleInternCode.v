(** Actual let/projection intern bodies: triple hash, source scratch-child
    skip, persistent-first search when allowed, then scratch search/insertion. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaTripleExprLayout AguaLArenaPackedInternCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaTripleExprLayout AguaLArenaPackedInternCode.
Unset Implicit Arguments.
Module AguaLArenaTripleInternCode.
Definition tripleFindCall name tier:=Call[5%nat;6%nat;7%nat;8%nat]name[Const tier;Var 0;Var 1;Var 2;Var 3].
Definition triplePushCall name tier:=Call[6%nat]name[Const tier;Var 0;Var 1;Var 2;Var 7].
Definition tripleReturn base:=Return[Binary BAdd(Const base)(Var 6)].
Definition tripleHit base:=Ite(Compare Ne(Var 5)(Const(W 0)))(tripleReturn base)Skip.
Definition tripleScratch findName pushName sb:=Seq(tripleFindCall findName(W 1))
 (Seq(tripleHit sb)(Seq(triplePushCall pushName(W 1))(tripleReturn sb))).
Definition tripleSkipExpr kind:=Binary BAnd(Binary BShr
 (match kind with TLet=>Binary BOr(Binary BOr(Var 0)(Var 1))(Var 2)|TProj=>Binary BOr(Var 0)(Var 2)end)(Const(W 31)))(Const(W 1)).
Definition tripleSkip kind a b c:=evalBin BAnd(evalBin BShr
 (match kind with TLet=>evalBin BOr(evalBin BOr a b)c|TProj=>evalBin BOr a c end)(W 31))(W 1).
Definition tripleInternTail findName pushName pb sb:=
 Seq(Ite(Compare Eq(Var 4)(Const(W 0)))(Seq(tripleFindCall findName(W 0))(tripleHit pb))Skip)
 (Seq(Ite packedOpen(tripleScratch findName pushName sb)Skip)(Seq(triplePushCall pushName(W 0))(tripleReturn pb))).
Definition tripleInternBody kind findName pushName pb sb:=Seq(Assign 3(fnvTripleExpr(Var 0)(Var 1)(Var 2)))
 (Seq(Assign 4(Const(W 0)))(Seq(Ite packedOpen(Assign 4(tripleSkipExpr kind))Skip)(tripleInternTail findName pushName pb sb))).
Definition exactTripleIntern kind findName pushName pb sb:=FunDecl 3 9(tripleInternBody kind findName pushName pb sb).
End AguaLArenaTripleInternCode.
