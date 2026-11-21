(** Complete original declaration constant-value call equation, including
    each real child call, all errors and caller-local restoration. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLCallReframe AguaLRestoreStep AguaLFrontDeclCvCode.
Import ListNotations X64Words AguaL AguaLCallReframe AguaLRestoreStep AguaLFrontDeclCvCode.
Unset Implicit Arguments.
Module AguaLFrontDeclCvRun.
Definition declCvRun p k nameGet exprGet paramPut n ps ty s:=
 r<-invoke p k nameGet[n]s;;let '(nv,sn):=r in
 r<-invoke p k exprGet[ty]sn;;let '(tv,st):=r in
 r<-invoke p k paramPut[ps]st;;let '(pv,sp):=r in
 Ok([hd(W 0)nv;hd(W 0)tv;hd(W 0)pv;hd(W 0)(tl pv)],sp).
Local Opaque word byte U W invoke exec.
Theorem decl_cv_run p fuel name nameGet exprGet paramPut s n ps ty:
 lookup p name=Some(exactDeclCv nameGet exprGet paramPut)->
 invoke p(exec p(Datatypes.S fuel))name[n;ps;ty]s=declCvRun p(exec p fuel)nameGet exprGet paramPut n ps ty s.
Proof.
 intro Lookup;unfold invoke at 1;rewrite Lookup.
 change(restoreStep p(exec p fuel)(declCvBody nameGet exprGet paramPut)s(localsInit[n;ps;ty])=
 declCvRun p(exec p fuel)nameGet exprGet paramPut n ps ty s).
 unfold declCvBody,declCvRun.
 rewrite(restore_call p(exec p fuel)[3%nat]nameGet[Var 0]
 (Seq(Call[4%nat]exprGet[Var 2])(Seq(Call[5%nat;6%nat]paramPut[Var 1])(Return[Var 3;Var 4;Var 5;Var 6])))
 s(localsInit[n;ps;ty])[n])by reflexivity.
 destruct(invoke p(exec p fuel)nameGet[n]s)as[[nv sn]|error];cbn[bind];[|reflexivity].
 rewrite(restore_call p(exec p fuel)[4%nat]exprGet[Var 2]
 (Seq(Call[5%nat;6%nat]paramPut[Var 1])(Return[Var 3;Var 4;Var 5;Var 6]))
 sn(assignLocals(localsInit[n;ps;ty])[3%nat]nv)[ty])by reflexivity.
 destruct(invoke p(exec p fuel)exprGet[ty]sn)as[[tv st]|error];cbn[bind];[|reflexivity].
 rewrite(restore_call p(exec p fuel)[5%nat;6%nat]paramPut[Var 1](Return[Var 3;Var 4;Var 5;Var 6])
 st(assignLocals(assignLocals(localsInit[n;ps;ty])[3%nat]nv)[4%nat]tv)[ps])by reflexivity.
 destruct(invoke p(exec p fuel)paramPut[ps]st)as[[pv sp]|error];cbn[bind];[|reflexivity].
 apply restore_return;reflexivity.
Qed.
End AguaLFrontDeclCvRun.
Print Assumptions AguaLFrontDeclCvRun.decl_cv_run.
