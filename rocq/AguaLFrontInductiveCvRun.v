(** Literal execution equation for ind_cv. No child result is supplied: each
    child invocation is extracted from the original enclosing execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLRestoreStep AguaLFrontInductiveCvCode.
Import ListNotations X64Words AguaL AguaLRestoreStep AguaLFrontInductiveCvCode.
Unset Implicit Arguments.
Module AguaLFrontInductiveCvRun.
Definition indCvRun p k nameGet exprGet paramPut q n ps ty s:=
 r<-invoke p k nameGet[n]s;;let '(nv,sn):=r in
 r<-invoke p k exprGet[ty]sn;;let '(tv,st):=r in
 r<-invoke p k paramPut[ps]st;;let '(pv,sp):=r in
 restoreStep p k indCvStores sp
 (assignLocals(assignLocals(assignLocals(localsInit[q;n;ps;ty])[4%nat]nv)[5%nat]tv)[6%nat;7%nat]pv).
Local Opaque word byte U W invoke exec.
Theorem ind_cv_run p fuel name nameGet exprGet paramPut s q n ps ty:
 lookup p name=Some(exactIndCv nameGet exprGet paramPut)->
 invoke p(exec p(Datatypes.S fuel))name[q;n;ps;ty]s=indCvRun p(exec p fuel)nameGet exprGet paramPut q n ps ty s.
Proof.
 intro Lookup;unfold invoke at 1;rewrite Lookup.
 change(restoreStep p(exec p fuel)(indCvBody nameGet exprGet paramPut)s(localsInit[q;n;ps;ty])=
 indCvRun p(exec p fuel)nameGet exprGet paramPut q n ps ty s).
 unfold indCvBody,indCvRun.
 rewrite(restore_call p(exec p fuel)[4%nat]nameGet[Var 1]
 (Seq(Call[5%nat]exprGet[Var 3])(Seq(Call[6%nat;7%nat]paramPut[Var 2])indCvStores))
 s(localsInit[q;n;ps;ty])[n])by reflexivity.
 destruct(invoke p(exec p fuel)nameGet[n]s)as[[nv sn]|error];cbn[bind];[|reflexivity].
 rewrite(restore_call p(exec p fuel)[5%nat]exprGet[Var 3]
 (Seq(Call[6%nat;7%nat]paramPut[Var 2])indCvStores)
 sn(assignLocals(localsInit[q;n;ps;ty])[4%nat]nv)[ty])by reflexivity.
 destruct(invoke p(exec p fuel)exprGet[ty]sn)as[[tv st]|error];cbn[bind];[|reflexivity].
 rewrite(restore_call p(exec p fuel)[6%nat;7%nat]paramPut[Var 2]indCvStores
 st(assignLocals(assignLocals(localsInit[q;n;ps;ty])[4%nat]nv)[5%nat]tv)[ps])by reflexivity.
 destruct(invoke p(exec p fuel)paramPut[ps]st)as[[pv sp]|error];cbn[bind];reflexivity.
Qed.
End AguaLFrontInductiveCvRun.
Print Assumptions AguaLFrontInductiveCvRun.ind_cv_run.
