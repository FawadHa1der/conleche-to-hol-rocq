(** Exact ls_push append suffix: three record words, full fingerprint slots,
    derived metadata column58, and the original optional fingerprint growth. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLMapSource AguaLArenaFindRenaming
 AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaUniverseListReadCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLMapSource AguaLArenaFindRenaming
 AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaUniverseListReadCode.
Unset Implicit Arguments.
Module AguaLArenaUniverseListPushCode.
Definition universeListPushHead tail:=
 Seq(Assign 5(Ld64 1(Binary BAdd(Const(W 40))(Var 0))))
 (Seq(Ite(Compare Ule(Const(W 67108864))(Var 5))(Stop(Const(W 0)))Skip)
 (Seq(Ite(COr(Compare Ult(Len64T 39(Var 0))(Binary BMul(Binary BAdd(Var 5)(Const(W 1)))(Const(W 3))))
               (Compare Ule(Len64T 58(Var 0))(Var 5)))(Stop(Const(W 560)))Skip)
 (Seq(Assign 6(Binary BMul(Var 5)(Const(W 3))))(Seq(Assign 15(Ld64T 40(Var 0)(Const(W 0))))tail)))).
Definition universeListPushHash:=Assign 16(Var 3).
Definition universeListPushSlot:=Seq(Assign 17(Binary BAdd(Ld64T 40(Var 0)(Const(W 1)))(Const(W 2))))
 (Seq(St64T 40(Var 0)(Binary BAdd(Var 17)(Binary BMul(Var 4)(Const(W 2))))
  (Binary BAdd(Binary BAdd(Binary BMul(Ld64 1(Const(W 62)))(Var 0))(Var 5))(Const(W 1))))
 (St64T 40(Var 0)(Binary BAdd(Binary BAdd(Var 17)(Binary BMul(Var 4)(Const(W 2))))(Const(W 1)))(Var 16))).
Definition universeListPushInsert tail:=Seq(St64T 39(Var 0)(Var 6)(Var 1))
 (Seq(St64T 39(Var 0)(Binary BAdd(Var 6)(Const(W 1)))(Var 2))
 (Seq(St64T 39(Var 0)(Binary BAdd(Var 6)(Const(W 2)))(Var 3))
 (Seq universeListPushHash(Seq universeListPushSlot
 (Seq(St64 1(Binary BAdd(Const(W 40))(Binary BAnd(Var 0)(Const(W 1))))(Binary BAdd(Var 5)(Const(W 1))))tail))))).
Definition universeListPushColumn:=St64T 58(Var 0)(Var 5)(Var 7).
Definition universeListGrowCondition:=Compare Ult(Binary BMul(Binary BAdd(Var 15)(Const(W 8)))(Const(W 3)))
 (Binary BMul(Binary BAdd(Var 5)(Const(W 1)))(Const(W 4))).
Definition universeListPushBody growth:=universeListPushHead(universeListPushInsert
 (Seq universeListPushColumn(Seq(Ite universeListGrowCondition growth Skip)(Return[Var 5])))).
Definition exactUniverseListPush table growth:=FunDecl 5 37(Seq(universeListReadPrefix table)(universeListPushBody growth)).
Definition completeUniverseListPush table:=exactUniverseListPush table(mapS(lvF 13)(growCode 40 Fingerprint)).
End AguaLArenaUniverseListPushCode.
