(** Recover the actual normalized-field sort checks for a recorded
    constructor from the source checkAbsCtorSorts loops. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity.
Import ListNotations.
Unset Implicit Arguments.
Module AbsoluteFieldChecks.
Import BlockInstallation BlockPositivity.
Theorem constructor:forall ops env ctx cs os,checkAbsCtorSorts ops env ctx cs os=ret tt->forall j cv nf kinds ty,
  nth_error cs j=Some(cv,nf)->nth_error os j=Some(kinds,ty)->
  exists fvs tail sorts,allLevelParamsDefined(ctxLps ctx)ty=true /\
    openPisAtFvars nf ty(hiAt ctx 0)=Some(fvs,tail) /\
    checkStructFieldSortsI ops env(InductiveBlocks.levelIsProp(ctxSort ctx))false(ctxSort ctx)(hiAt ctx 0)fvs[]nf=ret sorts.
Proof.
  intros ops env ctx cs;induction cs as[|[cv nf]cs ih];intros[|[ks ty]os]hr[|j]c n kinds t hc ho;try discriminate.
  - cbn[checkAbsCtorSorts]in hr;apply bind_ok in hr as[[][hl hr]];apply guard_ok in hl as[hl _].
    apply bind_ok in hr as[[fvs tail][hf hr]];apply unwrap_ok in hf;apply bind_ok in hr as[sorts[hs hr]].
    inversion hc;inversion ho;subst;exists fvs,tail,sorts;auto.
  - cbn[checkAbsCtorSorts]in hr;apply bind_ok in hr as[[][hl hr]];
      apply bind_ok in hr as[[fvs tail][hf hr]];apply bind_ok in hr as[sorts[hs hr]];exact(ih os hr j c n kinds t hc ho).
Qed.
Theorem group:forall ops env ctx css oss,checkAbsCtorSortsAll ops env ctx css oss=ret tt->forall m cs os,
  nth_error css m=Some cs->nth_error oss m=Some os->checkAbsCtorSorts ops env ctx cs os=ret tt.
Proof.
  intros ops env ctx css;induction css as[|cs css ih];intros[|os oss]hr[|m]cs' os' hc ho;try discriminate.
  - cbn[checkAbsCtorSortsAll]in hr;apply bind_ok in hr as[[][hs hr]];inversion hc;inversion ho;subst;exact hs.
  - cbn[checkAbsCtorSortsAll]in hr;apply bind_ok in hr as[[][hs hr]];exact(ih oss hr m cs' os' hc ho).
Qed.
End AbsoluteFieldChecks.
Print Assumptions AbsoluteFieldChecks.constructor.
