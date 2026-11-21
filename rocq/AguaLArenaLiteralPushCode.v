(** Exact lit_push/lit_push_str syntax, sharing the discriminator-indexed
    four-word record append and complete original fingerprint growth. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLMapSource AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete.
Import ListNotations X64Words X64CompilerBin AguaL AguaLMapSource AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLiteralPushCode.
Definition literalPushHead tail:=Seq(Assign 5(Ld64 1(Binary BAdd(Const(W 2))(Var 0))))
 (Seq(Ite(Compare Ule(Const(W 67108864))(Var 5))(Stop(Const(W 0)))Skip)
 (Seq(Ite(Compare Ule(Binary BShr(Len64T 2(Var 0))(Const(W 2)))(Var 5))(Stop(Const(W 560)))Skip)
 (Seq(Assign 6(Binary BMul(Var 5)(Const(W 4))))(Seq(Assign 8(Ld64T 3(Var 0)(Const(W 0))))tail)))).
Definition literalPushHash:=Assign 9(Var 3).
Definition literalPushSlot:=Seq(Assign 10(Binary BAdd(Ld64T 3(Var 0)(Const(W 1)))(Const(W 2))))
 (Seq(St64T 3(Var 0)(Binary BAdd(Var 10)(Binary BMul(Var 4)(Const(W 2))))
 (Binary BAdd(Binary BAdd(Binary BMul(Ld64 1(Const(W 62)))(Var 0))(Var 5))(Const(W 1))))
 (St64T 3(Var 0)(Binary BAdd(Binary BAdd(Var 10)(Binary BMul(Var 4)(Const(W 2))))(Const(W 1)))(Var 9))).
Definition literalPushInsert kind tail:=Seq(St64T 2(Var 0)(Var 6)(Const kind))
 (Seq(St64T 2(Var 0)(Binary BAdd(Var 6)(Const(W 1)))(Var 1))
 (Seq(St64T 2(Var 0)(Binary BAdd(Var 6)(Const(W 2)))(Var 2))
 (Seq(St64T 2(Var 0)(Binary BAdd(Var 6)(Const(W 3)))(Var 3))
 (Seq literalPushHash(Seq literalPushSlot
 (Seq(St64 1(Binary BAdd(Const(W 2))(Binary BAnd(Var 0)(Const(W 1))))(Binary BAdd(Var 5)(Const(W 1))))tail)))))).
Definition literalGrowCondition:=Compare Ult(Binary BMul(Binary BAdd(Var 8)(Const(W 8)))(Const(W 3)))
 (Binary BMul(Binary BAdd(Var 5)(Const(W 1)))(Const(W 4))).
Definition literalPushBody kind growth:=literalPushHead(literalPushInsert kind(Seq(Ite literalGrowCondition growth Skip)(Return[Var 5]))).
Definition exactLiteralPush kind growth:=FunDecl 5 30(literalPushBody kind growth).
Definition completeLiteralPush kind:=exactLiteralPush kind(mapS(lvF 6)(growCode 3 Fingerprint)).
End AguaLArenaLiteralPushCode.
