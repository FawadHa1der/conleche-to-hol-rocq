(** Exact original recursive rule installation equation. Both the single-rule
    call and recursive continuation remain actual program invocations. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLRestoreStep AguaLFrontInductiveRulesCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLRestoreStep AguaLFrontInductiveRulesCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRulesRun.
Definition indRulesGoRun p k lo source count index s:=if U count<=?U index then Ok([W 0],s)else
 r<-invoke p k "parse_rule_d"[add lo(mul(W 11)index);add source(mul(W 3)index)]s;;let '(values,written):=r in
 r<-invoke p k "ind_rules_go"[lo;source;count;add index(W 1)]written;;let '(values,final):=r in Ok([W 0],final).
Local Opaque U W add mul invoke exec.
Theorem ind_rules_go_run p fuel s lo source count index:
 lookup p "ind_rules_go"=Some exactIndRulesGo->
 invoke p(exec p(Datatypes.S fuel))"ind_rules_go"[lo;source;count;index]s=
 indRulesGoRun p(exec p fuel)lo source count index s.
Proof.
 intro Lookup;unfold invoke at 1;rewrite Lookup.
 change(restoreStep p(exec p fuel)indRulesGoBody s(localsInit[lo;source;count;index])=
 indRulesGoRun p(exec p fuel)lo source count index s).
 unfold indRulesGoBody,indRulesGoRun.
 rewrite(restore_ite_sequence p(exec p fuel)(Compare Ule(Var 2)(Var 3))(Return[Const(W 0)])Skip
 (Seq(Call[4%nat]"parse_rule_d"[Binary BAdd(Var 0)(Binary BMul(Const(W 11))(Var 3));Binary BAdd(Var 1)(Binary BMul(Const(W 3))(Var 3))])
 (Seq(Call[4%nat]"ind_rules_go"[Var 0;Var 1;Var 2;Binary BAdd(Var 3)(Const(W 1))])(Return[Const(W 0)])))
 s(localsInit[lo;source;count;index])(U count<=?U index))by reflexivity.
 destruct(U count<=?U index)eqn:Done.
 - unfold restoreStep;cbn[step evalArgs evalE bind heap];destruct s;reflexivity.
 - match goal with |- _ = ?rhs=>change(restoreStep p(exec p fuel)
 (Seq(Call[4%nat]"parse_rule_d"[Binary BAdd(Var 0)(Binary BMul(Const(W 11))(Var 3));Binary BAdd(Var 1)(Binary BMul(Const(W 3))(Var 3))])
 (Seq(Call[4%nat]"ind_rules_go"[Var 0;Var 1;Var 2;Binary BAdd(Var 3)(Const(W 1))])(Return[Const(W 0)])))
 s(localsInit[lo;source;count;index])=rhs)end.
   rewrite(restore_call p(exec p fuel)[4%nat]"parse_rule_d"
   [Binary BAdd(Var 0)(Binary BMul(Const(W 11))(Var 3));Binary BAdd(Var 1)(Binary BMul(Const(W 3))(Var 3))]
   (Seq(Call[4%nat]"ind_rules_go"[Var 0;Var 1;Var 2;Binary BAdd(Var 3)(Const(W 1))])(Return[Const(W 0)]))
   s(localsInit[lo;source;count;index])[add lo(mul(W 11)index);add source(mul(W 3)index)])by reflexivity.
   destruct(invoke p(exec p fuel)"parse_rule_d"[add lo(mul(W 11)index);add source(mul(W 3)index)]s)as[[values written]|error];cbn[bind];[|reflexivity].
   rewrite(restore_call p(exec p fuel)[4%nat]"ind_rules_go"[Var 0;Var 1;Var 2;Binary BAdd(Var 3)(Const(W 1))]
   (Return[Const(W 0)])written(assignLocals(localsInit[lo;source;count;index])[4%nat]values)[lo;source;count;add index(W 1)])by reflexivity.
   destruct(invoke p(exec p fuel)"ind_rules_go"[lo;source;count;add index(W 1)]written)as[[values' final]|error];cbn[bind];[|reflexivity].
   apply restore_return;reflexivity.
Qed.
End AguaLFrontInductiveRulesRun.
Print Assumptions AguaLFrontInductiveRulesRun.ind_rules_go_run.
