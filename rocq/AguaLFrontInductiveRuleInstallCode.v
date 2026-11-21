(** Exact original parse_rule_d: two actual source-ID lookups followed by the
    complete eleven-word plain-rule layout, including all default fields. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontInductivePermanentConstants.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontInductivePermanentConstants.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRuleInstallCode.
Definition indRuleWords name fields rhs:=
 [name;fields;W 0;W 0;W 0;W 0;W 0;W 0;rhs;W 0;W 0].
Definition indRuleLast:=Seq(St64 68(Binary BAdd(Var 0)(Const(W 8)))(Var 3))
 (permanentConstants 0 9[W 0;W 0](Return[Const(W 0)])).
Definition indRuleStores:=Seq(St64 68(Var 0)(Var 2))
 (Seq(St64 68(Binary BAdd(Var 0)(Const(W 1)))(Ld64 71(Binary BAdd(Var 1)(Const(W 1)))))
 (permanentConstants 0 2[W 0;W 0;W 0;W 0;W 0;W 0]indRuleLast)).
Definition indRuleBody:=Seq(Call[2%nat]"name_get"[Ld64 71(Var 1)])
 (Seq(Call[3%nat]"expr_get"[Ld64 71(Binary BAdd(Var 1)(Const(W 2)))])indRuleStores).
Definition exactIndRule:=FunDecl 2 4 indRuleBody.
End AguaLFrontInductiveRuleInstallCode.
