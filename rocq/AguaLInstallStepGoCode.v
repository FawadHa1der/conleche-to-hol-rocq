(** Literal declaration dispatch after the installer's scratch entry. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words.
From ConLeche Require Import X64CompilerBin.
From ConLeche Require Import AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInstallStepGoCode.
Definition immediate checkName:=
 Seq(Call[5%nat]checkName[Var 0;Var 1])(Return[Var 5;Const(W 0);Const(W 0)]).
Definition deferred valueName flag kind:=
 Seq(Call[5%nat;7%nat]valueName[Var 0;Var 1;Const flag;Const kind])
 (Return[Var 5;Const(W 1);Var 7]).
Definition pinned pinName checkName valueName first last flag kind:=
 Seq(Call[4%nat]pinName[Var 3;Const first;Const last])
 (Seq(Ite(Compare Ne(Var 4)(Const(W 0)))(immediate checkName)Skip)
 (deferred valueName flag kind)).
Definition dispatch pinName checkName valueName:=
 Seq(Ite(Compare Eq(Var 2)(Const(W 2)))
   (pinned pinName checkName valueName(W 15)(W 30)(W 1)(W 0))Skip)
 (Seq(Ite(Compare Eq(Var 2)(Const(W 3)))(deferred valueName(W 2)(W 1))Skip)
 (Seq(Ite(Compare Eq(Var 2)(Const(W 4)))
   (pinned pinName checkName valueName(W 44)(W 46)(W 0)(W 2))Skip)
 (immediate checkName))).
Definition tagLoad:=Ld64 67(Binary BAdd(Const(W 1))(Binary BMul(Const(W 8))(Var 0))).
Definition nameLoad:=Binary BAnd
 (Ld64 67(Binary BAdd(Const(W 2))(Binary BMul(Const(W 8))(Var 0))))(Const(W 4294967295)).
Definition entryBody resetName pinName checkName valueName:=
 Seq(Call[6%nat]resetName[])
 (Seq(Assign 2 tagLoad)
 (Seq(Assign 3 nameLoad)(dispatch pinName checkName valueName))).
Definition entryFunction resetName pinName checkName valueName:=
 FunDecl 2 8(entryBody resetName pinName checkName valueName).
End AguaLInstallStepGoCode.
