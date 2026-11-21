(** The entire actual ordinary declaration invocation is reduced to its
    concrete child calls and original value dispatch, preserving every error. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLCallReframe AguaLRestoreStep AguaLFrontApplyDeclCode.
Import ListNotations X64Words AguaL AguaLCallReframe AguaLRestoreStep AguaLFrontApplyDeclCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontApplyDeclRun.
Definition applyDeclRun p k cv kind exprGet declPush tag n ps ty value hint height flags s:=
 r<-invoke p k cv[n;ps;ty]s;;let '(cvv,sc):=r in
 r<-invoke p k kind[tag;hint;height;flags]sc;;let '(kv,sk):=r in
 let dk:=hd(W 0)kv in
 r<-(if declHasValue dk then invoke p k exprGet[value]sk else Ok([W 0],sk));;let '(vv,sv):=r in
 r<-invoke p k declPush[dk;hd(W 0)cvv;hd(W 0)(tl(tl cvv));hd(W 0)(tl(tl(tl cvv)));
 hd(W 0)(tl cvv);hd(W 0)vv;hd(W 0)(tl kv);height]sv;;let '(_,sp):=r in Ok([W 0],sp).
Local Opaque word byte U W invoke exec.
Lemma apply_decl_finish_run p k declPush s ls kind name params count ty value aux height:
 evalArgs[Var 12;Var 8;Var 10;Var 11;Var 9;Var 14;Var 13;Var 6](State(heap s)ls)=
 Ok[kind;name;params;count;ty;value;aux;height]->
 restoreStep p k(applyDeclFinish declPush)s ls=
 (r<-invoke p k declPush[kind;name;params;count;ty;value;aux;height]s;;let '(_,sp):=r in Ok([W 0],sp)).
Proof.
 intro Args;unfold applyDeclFinish;rewrite(restore_call p k[15%nat]declPush _ (Return[Const(W 0)])s ls _ Args).
 destruct(invoke p k declPush[kind;name;params;count;ty;value;aux;height]s)as[[pv sp]|error];cbn[bind];[|reflexivity].
 apply restore_return;reflexivity.
Qed.
Theorem apply_decl_run p fuel name cv kind exprGet declPush tag n ps ty value hint height flags s:
 lookup p name=Some(exactApplyDecl cv kind exprGet declPush)->
 invoke p(exec p(Datatypes.S fuel))name[tag;n;ps;ty;value;hint;height;flags]s=
 applyDeclRun p(exec p fuel)cv kind exprGet declPush tag n ps ty value hint height flags s.
Proof.
 intro Lookup;unfold invoke at 1;rewrite Lookup.
 change(restoreStep p(exec p fuel)(applyDeclBody cv kind exprGet declPush)s(localsInit[tag;n;ps;ty;value;hint;height;flags])=
 applyDeclRun p(exec p fuel)cv kind exprGet declPush tag n ps ty value hint height flags s).
 unfold applyDeclBody,applyDeclRun.
 rewrite(restore_call p(exec p fuel)[8%nat;9%nat;10%nat;11%nat]cv[Var 1;Var 2;Var 3]
 (applyDeclTail kind exprGet declPush)s(localsInit[tag;n;ps;ty;value;hint;height;flags])[n;ps;ty])by reflexivity.
 destruct(invoke p(exec p fuel)cv[n;ps;ty]s)as[[cvv sc]|error];cbn[bind];[|reflexivity].
 unfold applyDeclTail.
 rewrite(restore_call p(exec p fuel)[12%nat;13%nat]kind[Var 0;Var 5;Var 6;Var 7]
 (applyDeclValue exprGet declPush)sc(assignLocals(localsInit[tag;n;ps;ty;value;hint;height;flags])[8%nat;9%nat;10%nat;11%nat]cvv)
 [tag;hint;height;flags])by reflexivity.
 destruct(invoke p(exec p fuel)kind[tag;hint;height;flags]sc)as[[kv sk]|error];cbn[bind];[|reflexivity].
 unfold applyDeclValue.
 rewrite(restore_ite_sequence p(exec p fuel)applyDeclCondition(Call[14%nat]exprGet[Var 4])
 (Assign 14(Const(W 0)))(applyDeclFinish declPush)sk
 (assignLocals(assignLocals(localsInit[tag;n;ps;ty;value;hint;height;flags])[8%nat;9%nat;10%nat;11%nat]cvv)[12%nat;13%nat]kv)
 (declHasValue(hd(W 0)kv))).
 2:{ cbn[applyDeclCondition evalC evalE evalCmp bind locals assignLocals Nat.eqb hd tl];
     unfold declHasValue,X64Words.eqb;change(U(W 2))with 2;change(U(W 3))with 3;change(U(W 4))with 4;
     destruct(U(hd(W 0)kv)=?2);destruct(U(hd(W 0)kv)=?3);reflexivity. }
 destruct(declHasValue(hd(W 0)kv))eqn:Has.
 - rewrite(restore_call p(exec p fuel)[14%nat]exprGet[Var 4](applyDeclFinish declPush)sk
   (assignLocals(assignLocals(localsInit[tag;n;ps;ty;value;hint;height;flags])[8%nat;9%nat;10%nat;11%nat]cvv)[12%nat;13%nat]kv)[value])by reflexivity.
   destruct(invoke p(exec p fuel)exprGet[value]sk)as[[vv sv]|error];cbn[bind];[|reflexivity].
   apply apply_decl_finish_run;reflexivity.
 - cbn[bind];change(restoreStep p(exec p fuel)(applyDeclFinish declPush)sk
   (fun i=>if Nat.eqb i 14 then W 0 else
   assignLocals(assignLocals(localsInit[tag;n;ps;ty;value;hint;height;flags])[8%nat;9%nat;10%nat;11%nat]cvv)[12%nat;13%nat]kv i)=
   (r<-invoke p(exec p fuel)declPush[hd(W 0)kv;hd(W 0)cvv;hd(W 0)(tl(tl cvv));hd(W 0)(tl(tl(tl cvv)));
   hd(W 0)(tl cvv);W 0;hd(W 0)(tl kv);height]sk;;let '(_,sp):=r in Ok([W 0],sp))).
   apply apply_decl_finish_run;reflexivity.
Qed.
End AguaLFrontApplyDeclRun.
Print Assumptions AguaLFrontApplyDeclRun.apply_decl_run.
