(** Complete original rule-list guard, allocation, actual recursive call and
    pointer/count return. No allocation or child-execution witness is supplied. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLRestoreStep AguaLFrontInductiveRulesCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLRestoreStep AguaLFrontInductiveRulesCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRulesAllocateRun.
Definition indRulesRun p k source count s:=if 4294967296<=?U count then Error(Aborted(W 564))else
 r<-invoke p k "dind_alloc"[mul(W 11)count]s;;let '(values,allocated):=r in
 let lo:=hd(W 0)values in
 r<-invoke p k "ind_rules_go"[lo;source;count;W 0]allocated;;let '(values,final):=r in Ok([lo;count],final).
Local Opaque U W add mul invoke exec.
Theorem ind_rules_run p fuel s source count:
 lookup p "ind_rules"=Some exactIndRules->
 invoke p(exec p(Datatypes.S fuel))"ind_rules"[source;count]s=indRulesRun p(exec p fuel)source count s.
Proof.
 intro Lookup;unfold invoke at 1;rewrite Lookup.
 change(restoreStep p(exec p fuel)indRulesBody s(localsInit[source;count])=indRulesRun p(exec p fuel)source count s).
 unfold indRulesBody,indRulesRun.
 rewrite(restore_guard p(exec p fuel)(Compare Ule(Const(W 4294967296))(Var 1))(W 564)
 (Seq(Call[2%nat]"dind_alloc"[Binary BMul(Const(W 11))(Var 1)])
 (Seq(Call[3%nat]"ind_rules_go"[Var 2;Var 0;Var 1;Const(W 0)])(Return[Var 2;Var 1])))
 s(localsInit[source;count])(4294967296<=?U count))by reflexivity.
 destruct(4294967296<=?U count);[reflexivity|].
 rewrite(restore_call p(exec p fuel)[2%nat]"dind_alloc"[Binary BMul(Const(W 11))(Var 1)]
 (Seq(Call[3%nat]"ind_rules_go"[Var 2;Var 0;Var 1;Const(W 0)])(Return[Var 2;Var 1]))
 s(localsInit[source;count])[mul(W 11)count])by reflexivity.
 destruct(invoke p(exec p fuel)"dind_alloc"[mul(W 11)count]s)as[[values allocated]|error];cbn[bind];[|reflexivity].
 rewrite(restore_call p(exec p fuel)[3%nat]"ind_rules_go"[Var 2;Var 0;Var 1;Const(W 0)](Return[Var 2;Var 1])
 allocated(assignLocals(localsInit[source;count])[2%nat]values)[hd(W 0)values;source;count;W 0])by reflexivity.
 destruct(invoke p(exec p fuel)"ind_rules_go"[hd(W 0)values;source;count;W 0]allocated)as[[values' final]|error];cbn[bind];[|reflexivity].
 apply restore_return;reflexivity.
Qed.
End AguaLFrontInductiveRulesAllocateRun.
Print Assumptions AguaLFrontInductiveRulesAllocateRun.ind_rules_run.
