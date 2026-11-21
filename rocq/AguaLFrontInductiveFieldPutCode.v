(** Exact original field storage chooses the rule-list arena only for
    rule objects; every other object uses the record scratch arena. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveFieldPutCode.
Definition indFieldPutBody:=
 Seq(Ite(Compare Eq(Var 0)(Const(W 3)))
 (Seq(St64 71(Binary BAdd(Var 1)(Var 2))(Var 3))(Return[Const(W 0)]))Skip)
 (Seq(St64 70(Binary BAdd(Var 1)(Var 2))(Var 3))(Return[Const(W 0)])).
Definition exactIndFieldPut:=FunDecl 4 4 indFieldPutBody.
Definition indFieldArray kind:=if U kind=?3 then tier0 71 else tier0 70.
Definition indFieldMemory m kind base offset value:=set64 m(indFieldArray kind)(add base offset)value.
End AguaLFrontInductiveFieldPutCode.
