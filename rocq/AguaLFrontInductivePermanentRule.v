(** Full permanent plain-rule interpretation retains eleven physical words,
    the exact field count, constructor name and decoded arbitrary RHS. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory
 AguaLFrontNameMeaning AguaLFrontDeclRowMeaning AguaLFrontUtf8Declarations
 AguaLFrontInductivePermanentWords AguaLFrontInductiveRuleInstallCode.
Import ListNotations X64Words AguaL AguaLArenaMemory
 AguaLFrontNameMeaning AguaLFrontDeclRowMeaning AguaLFrontUtf8Declarations
 AguaLFrontInductivePermanentWords AguaLFrontInductiveRuleInstallCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductivePermanentRule.
Definition PermanentRuleFields m q name fields rhs:=forall index,(index<11)%nat->
 readWord m(tier0 68)(permanentAddress q index)=nth index(indRuleWords name fields rhs)(W 0).
Definition PermanentRuleMeaning levels m q decoded:=exists nh fields eh name rhs,
 PermanentRuleFields m q nh fields eh/\FrontNameMeaning m nh name/\
 FullExpressionReadback levels m eh rhs/\
 decodeRule(mkRecRule name(Z.to_nat(U fields))0 FirePlain rhs false false)=Some decoded.
End AguaLFrontInductivePermanentRule.
