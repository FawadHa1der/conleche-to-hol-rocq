(** Complete actual constant-node equation. The list loader and both
    interners execute as real calls, with the original handle bound and errors. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLCallReframe AguaLRestoreStep AguaLFrontNodeConstCode.
Import ListNotations X64Words AguaL AguaLCallReframe AguaLRestoreStep AguaLFrontNodeConstCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNodeConstRun.
Definition nodeConstRun p k nameGet listPut listIntern constName a b s:=
 r<-invoke p k nameGet[a]s;;let '(nv,sn):=r in
 r<-invoke p k listPut[b]sn;;let '(pv,sp):=r in
 r<-invoke p k listIntern[hd(W 0)pv;hd(W 0)(tl pv)]sp;;let '(lv,sl):=r in
 if U(W 4294967296)<=?U(hd(W 0)lv)then Error(Aborted(W 0))else
 firstCallResult(invoke p k constName[hd(W 0)nv;hd(W 0)lv]sl).
Local Opaque word byte U W invoke exec.
Lemma node_const_finish_run p k constName s ls n l:
 ls 2%nat=n->ls 5%nat=l->
 restoreStep p k(nodeConstFinish constName)s ls=
 if U(W 4294967296)<=?U l then Error(Aborted(W 0))else firstCallResult(invoke p k constName[n;l]s).
Proof.
 intros Name List;unfold nodeConstFinish.
 rewrite(restore_guard p k(Compare Ule(Const(W 4294967296))(Var 5))(W 0)
 (Seq(Call[6%nat]constName[Var 2;Var 5])(Return[Var 6]))s ls(U(W 4294967296)<=?U l))
 by(cbn[evalC evalE evalCmp bind locals];now rewrite List).
 destruct(U(W 4294967296)<=?U l);[reflexivity|].
 apply restore_call_return;cbn[evalArgs evalE bind locals];now rewrite Name,List.
Qed.
Theorem node_const_run p fuel name nameGet listPut listIntern constName s a b:
 lookup p name=Some(exactNodeConst nameGet listPut listIntern constName)->
 invoke p(exec p(Datatypes.S fuel))name[a;b]s=nodeConstRun p(exec p fuel)nameGet listPut listIntern constName a b s.
Proof.
 intro Lookup;unfold invoke at 1;rewrite Lookup.
 change(restoreStep p(exec p fuel)(nodeConstBody nameGet listPut listIntern constName)s(localsInit[a;b])=
 nodeConstRun p(exec p fuel)nameGet listPut listIntern constName a b s).
 unfold nodeConstBody,nodeConstRun.
 rewrite(restore_call p(exec p fuel)[2%nat]nameGet[Var 0]
 (Seq(Call[3%nat;4%nat]listPut[Var 1])(Seq(Call[5%nat]listIntern[Var 3;Var 4])(nodeConstFinish constName)))
 s(localsInit[a;b])[a])by reflexivity.
 destruct(invoke p(exec p fuel)nameGet[a]s)as[[nv sn]|error];cbn[bind];[|reflexivity].
 rewrite(restore_call p(exec p fuel)[3%nat;4%nat]listPut[Var 1]
 (Seq(Call[5%nat]listIntern[Var 3;Var 4])(nodeConstFinish constName))sn(assignLocals(localsInit[a;b])[2%nat]nv)[b])by reflexivity.
 destruct(invoke p(exec p fuel)listPut[b]sn)as[[pv sp]|error];cbn[bind];[|reflexivity].
 rewrite(restore_call p(exec p fuel)[5%nat]listIntern[Var 3;Var 4](nodeConstFinish constName)
 sp(assignLocals(assignLocals(localsInit[a;b])[2%nat]nv)[3%nat;4%nat]pv)[hd(W 0)pv;hd(W 0)(tl pv)])by reflexivity.
 destruct(invoke p(exec p fuel)listIntern[hd(W 0)pv;hd(W 0)(tl pv)]sp)as[[lv sl]|error];cbn[bind];[|reflexivity].
 apply node_const_finish_run;reflexivity.
Qed.
End AguaLFrontNodeConstRun.
Print Assumptions AguaLFrontNodeConstRun.node_const_run.
