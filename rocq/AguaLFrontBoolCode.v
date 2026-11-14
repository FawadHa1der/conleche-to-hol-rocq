(** Exact emitted scan_bool and its two literal comparisons. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontMatchCode AguaLFrontMatchTotal.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontMatchCode AguaLFrontMatchTotal.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontBoolCode.
Definition boolLiteralBytes :=map B[116;114;117;101;102;97;108;115;101].
Definition boolBody name:=Seq(Call[1%nat]name[Var 0;Const(W 0);Const(W 4)])
 (Seq(Ite(Compare Ne(Var 1)(Const(W 0)))(Return[Const(W 1);Const(W 1);Binary BAdd(Var 0)(Const(W 4))])Skip)
 (Seq(Call[1%nat]name[Var 0;Const(W 4);Const(W 5)])
 (Seq(Ite(Compare Ne(Var 1)(Const(W 0)))(Return[Const(W 1);Const(W 0);Binary BAdd(Var 0)(Const(W 5))])Skip)
 (Return[Const(W 0);Const(W 0);Var 0])))).
Definition exactBool name :=FunDecl 1 2(boolBody name).
Definition boolValue m index :=
 if negb(eqb(matchValue m boolLiteralBytes index(W 0)(W 4)(W 0))(W 0))then[W 1;W 1;add index(W 4)]else
 if negb(eqb(matchValue m boolLiteralBytes index(W 4)(W 5)(W 0))(W 0))then[W 1;W 0;add index(W 5)]else
 [W 0;W 0;index].
End AguaLFrontBoolCode.
