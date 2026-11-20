(** Complete let-node execution equation; errors and all real heap effects
    are retained rather than postulating successful getters or construction. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLCallReframe AguaLRestoreStep AguaLFrontNodeLetCode.
Import ListNotations X64Words AguaL AguaLCallReframe AguaLRestoreStep AguaLFrontNodeLetCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNodeLetRun.
Definition nodeLetRun p k getName mkName a b c s:=
 r<-invoke p k getName[a]s;;let '(av,sa):=r in
 r<-invoke p k getName[b]sa;;let '(bv,sb):=r in
 r<-invoke p k getName[c]sb;;let '(cv,sc):=r in
 firstCallResult(invoke p k mkName[hd(W 0)av;hd(W 0)bv;hd(W 0)cv]sc).
Local Opaque word byte U W invoke exec.
Theorem node_let_run p fuel name getName mkName s a b c:
 lookup p name=Some(exactNodeLet getName mkName)->
 invoke p(exec p(Datatypes.S fuel))name[a;b;c]s=nodeLetRun p(exec p fuel)getName mkName a b c s.
Proof.
 intro Lookup;unfold invoke at 1;rewrite Lookup.
 change(restoreStep p(exec p fuel)(nodeLetBody getName mkName)s(localsInit[a;b;c])=
 nodeLetRun p(exec p fuel)getName mkName a b c s).
 unfold nodeLetBody,nodeLetRun.
 rewrite(restore_call p(exec p fuel)[3%nat]getName[Var 0]
 (Seq(Call[4%nat]getName[Var 1])(Seq(Call[5%nat]getName[Var 2])(Seq(Call[6%nat]mkName[Var 3;Var 4;Var 5])(Return[Var 6]))))
 s(localsInit[a;b;c])[a])by reflexivity.
 destruct(invoke p(exec p fuel)getName[a]s)as[[av sa]|error];cbn[bind];[|reflexivity].
 rewrite(restore_call p(exec p fuel)[4%nat]getName[Var 1]
 (Seq(Call[5%nat]getName[Var 2])(Seq(Call[6%nat]mkName[Var 3;Var 4;Var 5])(Return[Var 6])))
 sa(assignLocals(localsInit[a;b;c])[3%nat]av)[b])by reflexivity.
 destruct(invoke p(exec p fuel)getName[b]sa)as[[bv sb]|error];cbn[bind];[|reflexivity].
 rewrite(restore_call p(exec p fuel)[5%nat]getName[Var 2]
 (Seq(Call[6%nat]mkName[Var 3;Var 4;Var 5])(Return[Var 6]))
 sb(assignLocals(assignLocals(localsInit[a;b;c])[3%nat]av)[4%nat]bv)[c])by reflexivity.
 destruct(invoke p(exec p fuel)getName[c]sb)as[[cv sc]|error];cbn[bind];[|reflexivity].
 apply restore_call_return;reflexivity.
Qed.
End AguaLFrontNodeLetRun.
Print Assumptions AguaLFrontNodeLetRun.node_let_run.
