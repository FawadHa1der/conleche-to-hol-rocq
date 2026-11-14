(** Exact read_nat syntax: 18-digit sentinel, one/two packed word paths,
    and the real checked scalar loop used by the remaining cases. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontDecimalWord.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontDecimalWord.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontReadNatCode.
Definition decimalStepExpr:=Binary BAdd(Binary BMul(Var 2)(Const(W 10)))
 (Binary BAnd(Binary BSub(Ld8 243(Var 0))(Const(W 48)))(Const(W 255))).
Definition readNatLoopBody:=Seq(Ite(Compare Ule(Var 1)(Var 0))(Return[Var 2])Skip)
 (Seq(Assign 2 decimalStepExpr)(Assign 0(Binary BAdd(Var 0)(Const(W 1))))).
Definition readNatLoop:=While(Compare Eq(Const(W 0))(Const(W 0)))readNatLoopBody.
Definition decimalMaskExpr top:=Binary BShl(Const(W 1085102592571150095))
 (Binary BShl(Binary BSub(Const(W top))(Var 3))(Const(W 3))).
Definition decimalLoadExpr back:=Ld8x8(ArrBytes 243)(Binary BSub(Var 1)(Const(W back))).
Definition decimalStage target factor shift mask:=Assign target
 (Binary BAnd(Binary BShr(Binary BMul(Var target)(Const(W factor)))(Const(W shift)))(Const(W mask))).
Definition decimalFinish target:=Binary BShr(Binary BMul(Var target)(Const(W 42949672960001)))(Const(W 32)).
Definition readNatOne:=Seq(Assign 4(Binary BAnd(decimalLoadExpr 8)(decimalMaskExpr 7)))
 (Seq(decimalStage 4 2561 8 71777214294589695)
 (Seq(decimalStage 4 6553601 16 281470681808895)(Return[decimalFinish 4]))).
Definition readNatTwo:=Seq(Assign 4(Binary BAnd(decimalLoadExpr 16)(decimalMaskExpr 15)))
 (Seq(decimalStage 4 2561 8 71777214294589695)
 (Seq(decimalStage 4 6553601 16 281470681808895)
 (Seq(Assign 5(Binary BAnd(decimalLoadExpr 8)(Const(W 1085102592571150095))))
 (Seq(decimalStage 5 2561 8 71777214294589695)
 (Seq(decimalStage 5 6553601 16 281470681808895)
 (Return[Binary BAdd(Binary BMul(decimalFinish 4)(Const(W 100000000)))(decimalFinish 5)])))))).
Definition readNatBody:=Seq
 (Ite(Compare Ult(Binary BAdd(Var 0)(Const(W 18)))(Var 1))(Return[Const(W 18446744073709551615)])Skip)
 (Seq(Assign 3(Binary BSub(Binary BSub(Var 1)(Var 0))(Const(W 1))))
 (Seq(Ite(CAnd(Compare Ule(Const(W 8))(Var 1))(Compare Ule(Var 1)(Len8 243)))
   (Seq(Ite(Compare Ult(Var 3)(Const(W 8)))readNatOne Skip)
     (Ite(CAnd(Compare Ult(Var 3)(Const(W 16)))(Compare Ule(Const(W 16))(Var 1)))readNatTwo Skip))Skip)
 (Seq readNatLoop(Return[Const(W 0)])))).
Definition exactReadNat:=FunDecl 2 6 readNatBody.
End AguaLFrontReadNatCode.
