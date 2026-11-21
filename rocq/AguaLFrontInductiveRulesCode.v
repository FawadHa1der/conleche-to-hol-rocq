(** Exact original rule-vector allocation and recursive installation. The
    cardinality guard is checked before multiplication and allocation. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRulesCode.
Definition indRulesGoBody:=Seq(Ite(Compare Ule(Var 2)(Var 3))(Return[Const(W 0)])Skip)
 (Seq(Call[4%nat]"parse_rule_d"
 [Binary BAdd(Var 0)(Binary BMul(Const(W 11))(Var 3));Binary BAdd(Var 1)(Binary BMul(Const(W 3))(Var 3))])
 (Seq(Call[4%nat]"ind_rules_go"[Var 0;Var 1;Var 2;Binary BAdd(Var 3)(Const(W 1))])(Return[Const(W 0)]))).
Definition exactIndRulesGo:=FunDecl 4 5 indRulesGoBody.
Definition indRulesBody:=Seq(Ite(Compare Ule(Const(W 4294967296))(Var 1))(Stop(Const(W 564)))Skip)
 (Seq(Call[2%nat]"dind_alloc"[Binary BMul(Const(W 11))(Var 1)])
 (Seq(Call[3%nat]"ind_rules_go"[Var 2;Var 0;Var 1;Const(W 0)])(Return[Var 2;Var 1]))).
Definition exactIndRules:=FunDecl 2 4 indRulesBody.
End AguaLFrontInductiveRulesCode.
