(** Complete per-constructor witnesses from accepted positivity runs,
    including the executed field walk, U4, and return-index guards. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity FlatPosDeriv FieldWalkFacts.
Import ListNotations.
Unset Implicit Arguments.
Module ConstructorWalkFacts.
Import BlockInstallation BlockPositivity ConstructorFieldWalk.
Definition CtorRun ctx ops env rec prog hi us ds names holes ca out :=
  exists crest ty sortU kinds nds rest st st',
    nestCrest names us ds holes(instantiateLevels(cv_lparams(fst ca))us(cv_type(fst ca)))=Some crest /\
    opInfer ops env hi crest=ret ty /\ opEnsureSort ops env hi ty=ret sortU /\
    nestFields(rec crest)prog hi(snd ca)0 crest st=ret(kinds,(nds,(rest,st'))) /\
    U4 kinds(snd ca)(closeTelescope nds hi rest) /\
    nestResHead rest=true /\
    forallb(fun x=>negb(nestOcc(ctxNames ctx)(ctxNumParams ctx)hi x))(getAppArgs rest)=true /\
    out=(kinds,closeTelescope nds hi rest).
Theorem nestCtors_runs : forall ctx ops env rec prog hi us ds names holes cs st outs st',
  nestCtors ctx ops env rec prog hi us ds names holes cs st=ret(outs,st') ->
  length outs=length cs /\ forall j ca,nth_error cs j=Some ca ->
  exists out,nth_error outs j=Some out /\ CtorRun ctx ops env rec prog hi us ds names holes ca out.
Proof.
  intros ctx ops env rec prog hi us ds names holes cs;induction cs as[|[cv nf]cs ih];intros st outs st' hr;cbn[nestCtors]in hr.
  - inversion hr;subst;split;[reflexivity|intros[|j]ca hc;discriminate].
  - apply bind_ok in hr as[[][hnd hr]];apply bind_ok in hr as[crest[hc hr]].
    apply bind_ok in hr as[ty[ht hr]];apply bind_ok in hr as[su[hu hr]].
    apply bind_ok in hr as[[ks[nds[cur st0]]][hf hr]];apply bind_ok in hr as[[][hdep hr]].
    apply bind_ok in hr as[[][hret hr]];apply bind_ok in hr as[[os st1][hcs hr]];inversion hr;subst outs st'.
    destruct(ih _ _ _ hcs)as[hl hrest];split;[simpl;lia|intros[|j]ca hca;simpl in hca|-*].
    + inversion hca;subst ca;exists(ks,closeTelescope nds hi cur);split;[reflexivity|].
      apply unwrap_ok in hc;apply guard_ok in hdep as[hdep _];apply guard_ok in hret as[hret _];apply andb_true_iff in hret as[hh ha].
      exists crest,ty,su,ks,nds,cur,st,st0;repeat split;assumption||reflexivity.
    + exact(hrest j ca hca).
Qed.
Definition FlatCtorD ops env ctx holes ca out :=
  exists crest ty sortU kinds ads nds rest,
    nestCrest(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes
      (instantiateLevels(cv_lparams(fst ca))(map LParam(ctxLps ctx))(cv_type(fst ca)))=Some crest /\
    opInfer ops env(hiAt ctx 0)crest=ret ty /\ opEnsureSort ops env(hiAt ctx 0)ty=ret sortU /\
    FieldsD ops env ctx [](snd ca)(hiAt ctx 0)crest kinds ads nds rest /\
    U4 kinds(snd ca)(closeTelescope nds(hiAt ctx 0)rest) /\
    nestResHead rest=true /\
    forallb(fun x=>negb(nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx 0)x))(getAppArgs rest)=true /\
    out=(kinds,closeTelescope nds(hiAt ctx 0)rest).
Theorem ctorRun_flat_deriv : forall ops env ctx holes ca out,
  CtorRun ctx ops env(fun crest=>nestPos ops env ctx(whnfWalkFuel crest))[](hiAt ctx 0)
    (map LParam(ctxLps ctx))(ctxParams ctx)(ctxNames ctx)holes ca out ->
  forallb kindFlat(fst out)=true -> FlatCtorD ops env ctx holes ca out.
Proof.
  intros ops env ctx holes ca out hr hk.
  destruct hr as [crest [ty [su [ks [nds [rest [st [st' hr]]]]]]]].
  destruct hr as [hc [ht [hu [hf [hu4 [hh [ha he]]]]]]];subst out.
  destruct(nestFields_flat_deriv ops env ctx [](snd ca)(whnfWalkFuel crest)(hiAt ctx 0)0 crest st ks nds rest st' hf hk)as[ads hd].
  rewrite Nat.add_0_r in hd;exists crest,ty,su,ks,ads,nds,rest;repeat split;assumption||reflexivity.
Qed.
Theorem checkBlockPositivity_run : forall ops env find p cvs css kinds normals st,
  checkBlockPositivity ops env find p cvs css=ret(kinds,(normals,st)) ->
  exists ctx holes outs,
    blockNestCtx p cvs find=ret(ctx,holes) /\ nestUniform ctx css=ret tt /\
    nestRoot ops env ctx holes css emptyState=ret(outs,st) /\
    checkAbsCtorSortsAll ops env ctx css outs=ret tt /\ kinds=map(map fst)outs /\ normals=map(map snd)outs.
Proof.
  intros ops env find p cvs css kinds normals st hr;unfold checkBlockPositivity in hr.
  apply bind_ok in hr as[[ctx holes][hc hr]];apply bind_ok in hr as[[][hu hr]].
  apply bind_ok in hr as[[outs st0][ho hr]];apply bind_ok in hr as[[][hs hr]];inversion hr;subst.
  exists ctx,holes,outs;repeat split;assumption||reflexivity.
Qed.
End ConstructorWalkFacts.
Print Assumptions ConstructorWalkFacts.nestCtors_runs.
Print Assumptions ConstructorWalkFacts.ctorRun_flat_deriv.
