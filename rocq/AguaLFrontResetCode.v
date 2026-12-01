(** The source reset clears three dense prefixes and invokes the three
    stamped sparse clears. The physical model retains all other words. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory
 AguaLArenaMemoLayout AguaLArenaMemoClearCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory
 AguaLArenaMemoLayout AguaLArenaMemoClearCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontResetCode.
Definition frontResetPrefix m:=set64(set64(set64 m(tier0 1)(W 70)(W 0))(tier0 1)(W 71)(W 0))(tier0 1)(W 72)(W 0).
Definition frontResetNames m:=memoClearMemory(MemoSchema 72(W 64))(frontResetPrefix m).
Definition frontResetLevels m:=memoClearMemory(MemoSchema 73(W 66))(frontResetNames m).
Definition frontResetMemory m:=memoClearMemory(MemoSchema 74(W 68))(frontResetLevels m).
Definition frontResetCalls clearNames clearLevels clearExprs:=
 Seq(Call[0%nat]clearNames[])(Seq(Call[0%nat]clearLevels[])(Seq(Call[0%nat]clearExprs[])(Return[Const(W 0)]))).
Definition frontResetBody clearNames clearLevels clearExprs:=
 Seq(St64 1(Const(W 70))(Const(W 0)))
 (Seq(St64 1(Const(W 71))(Const(W 0)))
 (Seq(St64 1(Const(W 72))(Const(W 0)))
 (frontResetCalls clearNames clearLevels clearExprs))).
Definition exactFrontReset clearNames clearLevels clearExprs:=FunDecl 0 1(frontResetBody clearNames clearLevels clearExprs).
End AguaLFrontResetCode.
