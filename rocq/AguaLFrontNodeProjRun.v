(** Complete real projection-node execution; the numeric NONE guard and
    every actual selected call are retained in the result equation. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLCallReframe AguaLRestoreStep AguaLFrontNodeProjCode.
Import ListNotations X64Words AguaL AguaLCallReframe AguaLRestoreStep AguaLFrontNodeProjCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNodeProjRun.
Definition nodeProjRun p k nameGet exprGet mkName a b c s:=
 if eqb b(W 18446744073709551615)then Error(Aborted(W 580))else
 r<-invoke p k nameGet[a]s;;let '(av,sa):=r in
 r<-invoke p k exprGet[c]sa;;let '(cv,sc):=r in
 firstCallResult(invoke p k mkName[hd(W 0)av;b;hd(W 0)cv]sc).
Local Opaque word byte U W eqb invoke exec.
Theorem node_proj_run p fuel name nameGet exprGet mkName s a b c:
 lookup p name=Some(exactNodeProj nameGet exprGet mkName)->
 invoke p(exec p(Datatypes.S fuel))name[a;b;c]s=nodeProjRun p(exec p fuel)nameGet exprGet mkName a b c s.
Proof.
 intro Lookup;unfold invoke at 1;rewrite Lookup.
 change(restoreStep p(exec p fuel)(nodeProjBody nameGet exprGet mkName)s(localsInit[a;b;c])=
 nodeProjRun p(exec p fuel)nameGet exprGet mkName a b c s).
 unfold nodeProjBody,nodeProjRun.
 rewrite(restore_guard p(exec p fuel)(Compare Eq(Var 1)(Const(W 18446744073709551615)))(W 580)
 (Seq(Call[3%nat]nameGet[Var 0])(Seq(Call[4%nat]exprGet[Var 2])(Seq(Call[5%nat]mkName[Var 3;Var 1;Var 4])(Return[Var 5]))))
 s(localsInit[a;b;c])(eqb b(W 18446744073709551615)))by reflexivity.
 destruct(eqb b(W 18446744073709551615));[reflexivity|].
 rewrite(restore_call p(exec p fuel)[3%nat]nameGet[Var 0]
 (Seq(Call[4%nat]exprGet[Var 2])(Seq(Call[5%nat]mkName[Var 3;Var 1;Var 4])(Return[Var 5])))s(localsInit[a;b;c])[a])by reflexivity.
 destruct(invoke p(exec p fuel)nameGet[a]s)as[[av sa]|error];cbn[bind];[|reflexivity].
 rewrite(restore_call p(exec p fuel)[4%nat]exprGet[Var 2]
 (Seq(Call[5%nat]mkName[Var 3;Var 1;Var 4])(Return[Var 5]))sa(assignLocals(localsInit[a;b;c])[3%nat]av)[c])by reflexivity.
 destruct(invoke p(exec p fuel)exprGet[c]sa)as[[cv sc]|error];cbn[bind];[|reflexivity].
 apply restore_call_return;reflexivity.
Qed.
End AguaLFrontNodeProjRun.
Print Assumptions AguaLFrontNodeProjRun.node_proj_run.
