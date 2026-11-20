(** Literal let/projection push layout: two checked record stores, FNV triple
    fingerprint, source count update and the original fingerprint growth. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLMapSource AguaLArenaFindRenaming
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaTripleExprLayout AguaLArenaTripleFindCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLMapSource AguaLArenaFindRenaming
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaTripleExprLayout AguaLArenaTripleFindCode.
Unset Implicit Arguments.
Module AguaLArenaTriplePushCode.
Definition tripleCountAddress kind:=countAddress(constructorSchema(tripleExprConstructor kind)).
Definition triplePushHead kind tail:=Seq(Assign 5(Ld64 1(Binary BAdd(Const(tripleCountAddress kind))(Var 0))))
 (Seq(Ite(Compare Ule(Const(W 67108864))(Var 5))(Stop(Const(W 0)))Skip)
 (Seq(Ite(Compare Ult(Len64T(tripleRecordArray kind)(Var 0))(Binary BMul(Binary BAdd(Var 5)(Const(W 1)))(Const(W 2))))(Stop(Const(W 560)))Skip)
 (Seq(Assign 6(Binary BMul(Var 5)(Const(W 2))))(Seq(Assign 8(Ld64T(tripleSlotArray kind)(Var 0)(Const(W 0))))tail)))).
Definition triplePushHash:=Seq(Assign 21(Var 1))(Seq(Assign 22(Var 2))(Seq(Assign 23(Var 3))
 (Seq(Assign 24(fnvTripleExpr(Var 21)(Var 22)(Var 23)))(Assign 9(Var 24))))).
Definition triplePushSlot kind:=Seq(Assign 10(Binary BAdd(Ld64T(tripleSlotArray kind)(Var 0)(Const(W 1)))(Const(W 2))))
 (Seq(St64T(tripleSlotArray kind)(Var 0)(Binary BAdd(Var 10)(Binary BMul(Var 4)(Const(W 2))))
 (Binary BAdd(Binary BAdd(Binary BMul(Ld64 1(Const(W 62)))(Var 0))(Var 5))(Const(W 1))))
 (St64T(tripleSlotArray kind)(Var 0)(Binary BAdd(Binary BAdd(Var 10)(Binary BMul(Var 4)(Const(W 2))))(Const(W 1)))(Var 9))).
Definition triplePushPacked kind:=Binary BOr(Var 1)(Binary BShl(match kind with TLet=>Var 2|TProj=>Var 3 end)(Const(W 32))).
Definition triplePushWide kind:=match kind with TLet=>Var 3|TProj=>Var 2 end.
Definition triplePushInsert kind tail:=Seq(St64T(tripleRecordArray kind)(Var 0)(Var 6)(triplePushPacked kind))
 (Seq(St64T(tripleRecordArray kind)(Var 0)(Binary BAdd(Var 6)(Const(W 1)))(triplePushWide kind))
 (Seq triplePushHash(Seq(triplePushSlot kind)
 (Seq(St64 1(Binary BAdd(Const(tripleCountAddress kind))(Binary BAnd(Var 0)(Const(W 1))))
 (Binary BAdd(Var 5)(Const(W 1))))tail)))).
Definition tripleGrowCondition:=Compare Ult(Binary BMul(Binary BAdd(Var 8)(Const(W 8)))(Const(W 3)))
 (Binary BMul(Binary BAdd(Var 5)(Const(W 1)))(Const(W 4))).
Definition triplePushBody kind growth:=triplePushHead kind(triplePushInsert kind(Seq(Ite tripleGrowCondition growth Skip)(Return[Var 5]))).
Definition exactTriplePush kind growth:=FunDecl 5 31(triplePushBody kind growth).
Definition completeTriplePush kind:=exactTriplePush kind(mapS(lvF 6)(growCode(tripleSlotArray kind)Fingerprint)).
End AguaLArenaTriplePushCode.
