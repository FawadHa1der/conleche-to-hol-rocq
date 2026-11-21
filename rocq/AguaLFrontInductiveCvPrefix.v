(** The actual ind_cv prefix is exactly the already-verified decl_cv loader.
    This derives its invocation from the enclosing successful execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLRestoreStep AguaLFrontDeclCvCode AguaLFrontDeclCvRun
 AguaLFrontInductivePermanentWords AguaLFrontInductiveCvCode AguaLFrontInductiveCvRun AguaLFrontInductiveCvStores.
Import ListNotations X64Words AguaL AguaLRestoreStep AguaLFrontDeclCvCode AguaLFrontDeclCvRun
 AguaLFrontInductivePermanentWords AguaLFrontInductiveCvCode AguaLFrontInductiveCvRun AguaLFrontInductiveCvStores.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCvPrefix.
Local Opaque U W add exec invoke.
Theorem ind_cv_prefix p fuel name cvName nameGet exprGet paramPut s q n ps ty returned final:
 lookup p name=Some(exactIndCv nameGet exprGet paramPut)->
 lookup p cvName=Some(exactDeclCv nameGet exprGet paramPut)->
 invoke p(exec p(Datatypes.S fuel))name[q;n;ps;ty]s=Ok(returned,final)->
 exists nh th base count loaded,
 invoke p(exec p(Datatypes.S fuel))cvName[n;ps;ty]s=Ok([nh;th;base;count],loaded)/\
 returned=[W 0]/\final=State(permanentWords(heap loaded)q 0[nh;add base(W 1);count;th])(locals loaded).
Proof.
 intros Lookup CvLookup Run;rewrite(ind_cv_run p fuel name nameGet exprGet paramPut s q n ps ty Lookup)in Run.
 unfold indCvRun in Run.
 destruct(invoke p(exec p fuel)nameGet[n]s)as[[nv sn]|error]eqn:Name;cbn[bind]in Run;[|discriminate].
 destruct(invoke p(exec p fuel)exprGet[ty]sn)as[[tv st]|error]eqn:TypeCall;cbn[bind]in Run;[|discriminate].
 destruct(invoke p(exec p fuel)paramPut[ps]st)as[[pv sp]|error]eqn:Params;cbn[bind]in Run;[|discriminate].
 apply ind_cv_stores in Run;cbn[assignLocals localsInit Nat.eqb]in Run.
 exists(hd(W 0)nv),(hd(W 0)tv),(hd(W 0)pv),(hd(W 0)(tl pv)),sp.
 split;[rewrite(decl_cv_run p fuel cvName nameGet exprGet paramPut s n ps ty CvLookup);unfold declCvRun;rewrite Name;cbn[bind];rewrite TypeCall;cbn[bind];rewrite Params;reflexivity|exact Run].
Qed.
End AguaLFrontInductiveCvPrefix.
Print Assumptions AguaLFrontInductiveCvPrefix.ind_cv_prefix.
