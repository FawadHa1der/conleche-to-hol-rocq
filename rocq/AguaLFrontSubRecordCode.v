(** Exact emitted sub_rec syntax. The object loop validates fields and fills
    four payload slots; the reused local x at15 is intentionally unused. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSubRecordCode.
Definition subRecordFail:=Return[Const(W 0);Const(W 0);Const(W 0);Const(W 0);Const(W 0)].
Definition subKeys0:=COr(Compare Eq(Var 12)(Const(W 13)))
 (COr(Compare Eq(Var 12)(Const(W 61)))(COr(Compare Eq(Var 12)(Const(W 62)))(Compare Eq(Var 12)(Const(W 47))))).
Definition subKeys1:=COr(Compare Eq(Var 12)(Const(W 3)))
 (COr(Compare Eq(Var 12)(Const(W 6)))(COr(Compare Eq(Var 12)(Const(W 58)))(Compare Eq(Var 12)(Const(W 16))))).
Definition subKeys2:=COr(Compare Eq(Var 12)(Const(W 65)))(Compare Eq(Var 12)(Const(W 17))).
Definition subSlots readName:=Ite subKeys0(Call[6%nat]readName[Var 13;Var 14])
 (Ite subKeys1(Call[7%nat]readName[Var 13;Var 14])
 (Ite(Compare Eq(Var 12)(Const(W 64)))(Assign 7(Var 13))
 (Ite subKeys2(Call[8%nat]readName[Var 13;Var 14])
 (Ite(Compare Eq(Var 12)(Const(W 34)))(Call[9%nat]readName[Var 13;Var 14])
 (Ite(Compare Eq(Var 12)(Const(W 56)))
 (Seq(Assign 7(Binary BAdd(Var 13)(Const(W 1))))(Assign 8(Binary BSub(Var 14)(Const(W 1)))))Skip))))).
Definition subRecordClose:=Seq
 (Ite(CAnd(Compare Ne(Var 4)(Const(W 0)))(Compare Ne(Var 5)(Const(W 0))))subRecordFail Skip)
 (Seq(Ite(Compare Ne(Binary BAnd(Var 5)(Var 2))(Var 2))subRecordFail Skip)
 (Return[Binary BAdd(Var 11)(Const(W 1));Var 6;Var 7;Var 8;Var 9])).
Definition subRecordSave readName:=Seq(subSlots readName)
 (Seq(Assign 5(Binary BOr(Var 5)(Var 16)))(Seq(Assign 3(Var 14))(Assign 4(Const(W 0))))).
Definition subRecordValue valueName readName:=Seq(Call[14%nat]valueName[Var 11;Var 12;Var 13])
 (Seq(Ite(Compare Ule(Var 14)(Var 11))subRecordFail Skip)(subRecordSave readName)).
Definition subRecordField bitName valueName readName:=Seq(Call[16%nat]bitName[Var 1;Var 12])
 (Seq(Ite(Compare Eq(Var 16)(Const(W 0)))subRecordFail Skip)
 (Seq(Ite(Compare Ne(Binary BAnd(Var 5)(Var 16))(Const(W 0)))subRecordFail Skip)
 (subRecordValue valueName readName))).
Definition subRecordBody memberName bitName valueName readName:=Seq
 (Call[10%nat;11%nat;4%nat;12%nat;13%nat]memberName[Var 3;Var 4])
 (Seq(Ite(Compare Eq(Var 10)(Const(W 0)))subRecordFail Skip)
 (Seq(Ite(Compare Eq(Var 10)(Const(W 1)))subRecordClose Skip)
 (subRecordField bitName valueName readName))).
Definition subRecordLoop memberName bitName valueName readName:=
 While(Compare Eq(Const(W 0))(Const(W 0)))(subRecordBody memberName bitName valueName readName).
Definition subRecordGuard:=CAnd(Compare Ult(Var 0)(Len8 243))(Compare Eq(Ld8 243(Var 0))(Const(W 123))).
Definition subRecordEntry memberName bitName valueName readName:=Seq(Ite(CNot subRecordGuard)subRecordFail Skip)
 (Seq(Assign 3(Binary BAdd(Var 0)(Const(W 1))))(Seq(Assign 4(Const(W 1)))
 (Seq(subRecordLoop memberName bitName valueName readName)subRecordFail))).
Definition exactSubRecord memberName bitName valueName readName:=FunDecl 3 17(subRecordEntry memberName bitName valueName readName).
Definition subKey0 key:=eqb key(W 13)||(eqb key(W 61)||(eqb key(W 62)||eqb key(W 47))).
Definition subKey1 key:=eqb key(W 3)||(eqb key(W 6)||(eqb key(W 58)||eqb key(W 16))).
Definition subKey2 key:=eqb key(W 65)||eqb key(W 17).
End AguaLFrontSubRecordCode.
